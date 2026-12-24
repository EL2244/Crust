import Sylvanite.Spec.Math.Leak.QPrfDefs
import Sylvanite.Spec.Leak.RedTell
/-! The leakage of the code, completed from that of `typK`. -/
namespace Sylvanite.Final.QPrfL
open Leak
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- An evaluation that fails although the tag is valid shows that `z` is zero. -/
noncomputable def retell (W : (C.suite N).Codec) : Retell (TQ C N) (TR C N) ℕ Shown where
  Γ := Shown × Bool
  key n := ((decode n).1.1, (decode n).1.2 ++ (decode n).2)
  upkeep n := ((decode n).1.1, (decode n).2 ++ (decode n).1.2 ++ loadEk P)
  other := (0, [])
  look ref tag len := afterTag W ref tag len []
  value γ b := (γ.1.1, γ.1.2 ++ if γ.2 then [[0], [if b then 0 else 1]] else [])

end Sylvanite.Final.QPrfL
