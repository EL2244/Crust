import Sylvanite.Spec.Code.Final.Meets
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Math.Protocol.Bytes.Full
import Sylvanite.Spec.Lemmas.Math.Protocol.Bytes.FactsVal
import Sylvanite.Spec.Math.Protocol.Bytes.WireOmu
/-!
The specification scheme `spec`: `scheme` for the codec `W` with its attempts, the predicate `Good` and the bridge
`β`.
-/
namespace Sylvanite.Impl.Code
open Final Bridge Function Hash Seeding Suite
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
  (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)
noncomputable abbrev spec := scheme W (attempts W) Good β

end Sylvanite.Impl.Code
