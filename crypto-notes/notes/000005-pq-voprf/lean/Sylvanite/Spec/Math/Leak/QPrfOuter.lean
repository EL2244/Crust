import Sylvanite.Spec.Math.Leak.QPrfTell
import Sylvanite.Spec.Math.Leak.Laws
import Sylvanite.Spec.Math.Quantum.PrfPwClaims
/-!
`restL`: what is left of the adversary after its keys, against independent oracles and `typK`, with the leakage of the
code.
-/
open ENNReal
namespace Sylvanite.Final.QPrfL
open Model Scheme Bridge Suites QPrf Setting Leak
open Quantum
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N)
  {M : Reg Bytes} {α : Type}

/-- What is left of the adversary after its keys, against independent oracles and `typK`. -/
noncomputable def restL (B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α) : Rest (T.regI M) α :=
  (retell T.W).after ((T.SL L).slimRest (T.LL L) (T.XL L) (T.EL L) (T.hat B))

end Sylvanite.Final.QPrfL
