import Lake
open Lake DSL

package door where

require cslib from git
  "https://github.com/leanprover/cslib.git" @ "2772f4212a5fc611583816c85b84f5d2032dc053"

@[default_target]
lean_lib Door where
