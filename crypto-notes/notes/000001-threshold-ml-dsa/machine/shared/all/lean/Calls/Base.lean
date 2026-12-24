import Model.Problems
import Lang.Base
/-! Programs over the hash functions, and the inputs of a call. -/
namespace Threshold
open Skel
open E2E (Y)

instance {Q A : Type} : Monad (Prog Q A) where
  pure := .ret
  bind := Prog.bind
/-- Programs over the three hash functions. -/
abbrev Orc := Prog XQ Y
/-- The first n bytes of the output of d on x. -/
def hash (d : Dom) (x : Bytes) (n : Nat) : Orc Bytes := xof (fun p => Prog.ask p .ret) d x n

/-- Public input, the approved message M', private input, and 128 fresh bytes. -/
structure In where
  (inp msg priv coins : Bytes)
end Threshold
