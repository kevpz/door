# Door Verification

Small Lean example showing an implementation checked against a specification.

The specification has two visible states:

```text
closed --opened--> open
open   --closed--> closed
```

The implementation has extra internal states:

```text
closed --τ--> opening --opened--> open
open   --τ--> closing --closed--> closed
```

Lean checks that the implementation preserves the specification's visible behavior, allowing silent
`τ` steps.

Run:

```bash
lake build
```

Main file:

```text
Door.lean
```
