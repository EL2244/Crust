import Problems.Env
import Lang.Base
/-! Programs over the hash functions, and the first bytes of an output. -/
namespace MlDsa
open Skel
open Problems (Y)

instance {Q A : Type} : Monad (Prog Q A) where
  pure := .ret
  bind := Prog.bind
/-- Programs over the two hash functions. -/
abbrev Orc := Prog XQ Y
/-- The first n bytes of the output of d on x. -/
def hash (d : Dom) (x : Bytes) (n : Nat) : Orc Bytes := xof (fun p => Prog.ask p .ret) d x n

end MlDsa
