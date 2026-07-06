import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Cslib.Foundations.Semantics.LTS.Bisimulation

/-!
# Door

The specification has only observable `opened`/`closed` steps. The implementation inserts silent
`τ` states before each observable action. Weak bisimilarity relates the initial closed states.
-/

namespace Door

open Cslib LTS

/-! ## Finite executable LTS -/

structure FiniteLTS (State Label : Type) where
  step : State → Label → Finset State

namespace FiniteLTS

def toLTS [DecidableEq State] (lts : FiniteLTS State Label) : LTS State Label :=
  LTS.mk fun s μ s' => s' ∈ lts.step s μ

instance [DecidableEq State] (lts : FiniteLTS State Label) :
    ∀ s μ s', Decidable (lts.toLTS.Tr s μ s') :=
  fun s μ s' => inferInstanceAs (Decidable (s' ∈ lts.step s μ))

end FiniteLTS

/-! ## Door model -/

inductive Label where
  | τ
  | opened
  | closed
deriving DecidableEq, Fintype

instance : HasTau Label := ⟨.τ⟩

inductive SpecState where
  | closed
  | open
deriving DecidableEq, Fintype

def spec : FiniteLTS SpecState Label where
  step
    | .closed, .opened => {.open}
    | .open, .closed => {.closed}
    | _, _ => ∅

inductive ImplState where
  | closed
  | opening
  | open
  | closing
deriving DecidableEq, Fintype

def impl : FiniteLTS ImplState Label where
  step
    | .closed, .τ => {.opening}
    | .opening, .opened => {.open}
    | .open, .τ => {.closing}
    | .closing, .closed => {.closed}
    | _, _ => ∅

/-! ## Finite weak-bisimilarity checker -/

def growUntilStable {α} [DecidableEq α] (grow : Finset α → Finset α) :
    Nat → Finset α → Finset α
  | 0, seen => seen
  | n + 1, seen =>
      let seen' := grow seen
      if seen' = seen then seen else growUntilStable grow n seen'

theorem growUntilStable_sound {α} [DecidableEq α] {grow : Finset α → Finset α} {p : α → Prop}
    (hgrow : ∀ seen, (∀ a, a ∈ seen → p a) → ∀ a, a ∈ grow seen → p a) :
    ∀ n seen, (∀ a, a ∈ seen → p a) →
      ∀ a, a ∈ growUntilStable grow n seen → p a := by
  intro n
  induction n with
  | zero =>
      intro seen hseen a ha
      exact hseen a ha
  | succ n ih =>
      intro seen hseen a ha
      rw [growUntilStable] at ha
      split at ha
      · exact hseen a ha
      · exact ih (grow seen) (hgrow seen hseen) a ha

def shrinkUntilStable {α} [DecidableEq α] (shrink : Finset α → Finset α) :
    Nat → Finset α → Finset α
  | 0, r => r
  | n + 1, r =>
      let r' := shrink r
      if r' = r then r else shrinkUntilStable shrink n r'

section SingleLTS

variable {State Label : Type}
variable [DecidableEq State] [Fintype State] [HasTau Label]
variable (lts : LTS State Label)
variable [∀ s s', Decidable (lts.Tr s HasTau.τ s')]

def tauGrowFromLTS (seen : Finset State) : Finset State :=
  Finset.univ.filter fun s' => s' ∈ seen ∨ ∃ s ∈ seen, lts.Tr s HasTau.τ s'

theorem tauGrowFromLTS_sound_from {start : State} {seen : Finset State}
    (hseen : ∀ s, s ∈ seen → lts.τSTr start s) {s' : State}
    (h : s' ∈ tauGrowFromLTS lts seen) :
    lts.τSTr start s' := by
  rw [tauGrowFromLTS] at h
  rw [Finset.mem_filter] at h
  rcases h.2 with hs | ⟨s, hs, htr⟩
  · exact hseen s' hs
  · exact Relation.ReflTransGen.tail (hseen s hs) htr

def tauClosureFromLTS (seen : Finset State) : Finset State :=
  growUntilStable (fun seen => tauGrowFromLTS lts seen) (Fintype.card State) seen

theorem tauClosureFromLTS_sound_from {start : State} {seen : Finset State}
    (hseen : ∀ s, s ∈ seen → lts.τSTr start s) {s' : State}
    (h : s' ∈ tauClosureFromLTS lts seen) :
    lts.τSTr start s' := by
  unfold tauClosureFromLTS at h
  exact growUntilStable_sound
    (fun seen hseen' s hs => tauGrowFromLTS_sound_from lts hseen' hs)
    (Fintype.card State) seen hseen s' h

theorem tauClosureFromLTS_sound {s s' : State} (h : s' ∈ tauClosureFromLTS lts {s}) :
    lts.τSTr s s' := by
  refine tauClosureFromLTS_sound_from lts ?_ h
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst x
  exact LTS.τSTr.refl

section WeakNext

variable [DecidableEq Label]
variable [∀ s μ s', Decidable (lts.Tr s μ s')]

def weakNextFromLTS (s : State) (μ : Label) : Finset State :=
  let pre := tauClosureFromLTS lts {s}
  Finset.univ.filter fun s' =>
    if μ = HasTau.τ then
      s' ∈ pre
    else
      ∃ mid ∈ pre, ∃ after, lts.Tr mid μ after ∧ s' ∈ tauClosureFromLTS lts {after}

omit [∀ s s', Decidable (lts.Tr s HasTau.τ s')] in
theorem weakNextFromLTS_sound {s s' : State} {μ : Label} (h : s' ∈ weakNextFromLTS lts s μ) :
    lts.STr s μ s' := by
  by_cases hμ : μ = HasTau.τ
  · subst μ
    rw [weakNextFromLTS] at h
    rw [Finset.mem_filter] at h
    simp only [↓reduceIte] at h
    exact (LTS.sTr_τSTr_iff lts).mpr (tauClosureFromLTS_sound lts h.2)
  · rw [weakNextFromLTS] at h
    rw [Finset.mem_filter] at h
    simp only [hμ, reduceIte] at h
    rcases h.2 with ⟨mid, hmid, after, htr, hpost⟩
    exact LTS.STr.tr (tauClosureFromLTS_sound lts hmid) htr
      (tauClosureFromLTS_sound lts hpost)

end WeakNext

end SingleLTS

section PairLTS

variable {State₁ State₂ Label : Type}
variable [DecidableEq State₁] [DecidableEq State₂]
variable [Fintype State₁] [Fintype State₂] [Fintype Label]
variable [DecidableEq Label] [HasTau Label]
variable (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label)
variable [∀ s μ s', Decidable (lts₁.Tr s μ s')]
variable [∀ s μ s', Decidable (lts₂.Tr s μ s')]

def PairSurvivesFromLTS (r : Finset (State₁ × State₂)) (p : State₁ × State₂) : Prop :=
  (∀ μ s₁', lts₁.Tr p.1 μ s₁' →
    ∃ s₂', s₂' ∈ weakNextFromLTS lts₂ p.2 μ ∧ (s₁', s₂') ∈ r) ∧
  (∀ μ s₂', lts₂.Tr p.2 μ s₂' →
    ∃ s₁', s₁' ∈ weakNextFromLTS lts₁ p.1 μ ∧ (s₁', s₂') ∈ r)

instance (r : Finset (State₁ × State₂)) (p : State₁ × State₂) :
    Decidable (PairSurvivesFromLTS lts₁ lts₂ r p) := by
  unfold PairSurvivesFromLTS
  infer_instance

def prunePairsFromLTS (r : Finset (State₁ × State₂)) : Finset (State₁ × State₂) :=
  r.filter fun p => PairSurvivesFromLTS lts₁ lts₂ r p

def derivedRelationFromLTS : Finset (State₁ × State₂) :=
  let candidates : Finset (State₁ × State₂) := Finset.univ
  shrinkUntilStable (fun r => prunePairsFromLTS lts₁ lts₂ r) candidates.card candidates

end PairLTS

/-! ## Public checker API -/

section FiniteLTSApi

variable {State₁ State₂ Label : Type}
variable [DecidableEq State₁] [DecidableEq State₂]
variable [Fintype State₁] [Fintype State₂] [Fintype Label]
variable [DecidableEq Label] [HasTau Label]

def weakBisimRel (lts₁ : FiniteLTS State₁ Label) (lts₂ : FiniteLTS State₂ Label) :
    Finset (State₁ × State₂) :=
  derivedRelationFromLTS lts₁.toLTS lts₂.toLTS

def weakBisimilar? (lts₁ : FiniteLTS State₁ Label) (lts₂ : FiniteLTS State₂ Label)
    (s₁ : State₁) (s₂ : State₂) : Bool :=
  let r := weakBisimRel lts₁ lts₂
  decide ((s₁, s₂) ∈ r ∧
    ∀ p, p ∈ r → PairSurvivesFromLTS lts₁.toLTS lts₂.toLTS r p)

theorem weakBisimRel_sound
    (lts₁ : FiniteLTS State₁ Label) (lts₂ : FiniteLTS State₂ Label) {s₁ : State₁}
    {s₂ : State₂}
    (hrel : (s₁, s₂) ∈ weakBisimRel lts₁ lts₂)
    (hstable :
      ∀ p, p ∈ weakBisimRel lts₁ lts₂ →
        PairSurvivesFromLTS lts₁.toLTS lts₂.toLTS (weakBisimRel lts₁ lts₂) p) :
    LTS.WeakBisimilarity lts₁.toLTS lts₂.toLTS s₁ s₂ := by
  rw [LTS.WeakBisimilarity.weakBisim_eq_swBisim]
  refine ⟨fun s₁ s₂ => (s₁, s₂) ∈ weakBisimRel lts₁ lts₂, hrel, ?_⟩
  intro a b hab μ
  have hp := hstable (a, b) hab
  constructor
  · intro a' htr
    obtain ⟨b', hb', hrel'⟩ := hp.1 μ a' htr
    exact ⟨b', weakNextFromLTS_sound lts₂.toLTS hb', hrel'⟩
  · intro b' htr
    obtain ⟨a', ha', hrel'⟩ := hp.2 μ b' htr
    exact ⟨a', weakNextFromLTS_sound lts₁.toLTS ha', hrel'⟩

theorem weakBisimilar?_sound
    (lts₁ : FiniteLTS State₁ Label) (lts₂ : FiniteLTS State₂ Label) {s₁ : State₁}
    {s₂ : State₂}
    (h : weakBisimilar? lts₁ lts₂ s₁ s₂ = true) :
    LTS.WeakBisimilarity lts₁.toLTS lts₂.toLTS s₁ s₂ := by
  have hcert :
      (s₁, s₂) ∈ weakBisimRel lts₁ lts₂ ∧
        ∀ p, p ∈ weakBisimRel lts₁ lts₂ →
          PairSurvivesFromLTS lts₁.toLTS lts₂.toLTS (weakBisimRel lts₁ lts₂) p := by
    simpa [weakBisimilar?] using h
  exact weakBisimRel_sound lts₁ lts₂ hcert.1 hcert.2

end FiniteLTSApi

/-! ## Verification -/

example : weakBisimilar? impl spec .closed .closed = true := by
  decide

example : LTS.WeakBisimilarity impl.toLTS spec.toLTS .closed .closed :=
  weakBisimilar?_sound impl spec (s₁ := .closed) (s₂ := .closed) (by decide)

end Door
