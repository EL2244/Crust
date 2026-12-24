import Sylvanite.Spec.Math.Final.Setting
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Final.RedEcho
import Sylvanite.Spec.Lemmas.Math.Protocol.Observe
/-! The scheme `S₀` whose only leakage is the number of attempts, and its client simulator `X₀`. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
namespace Setting
variable (T : Setting C N)
/-- The scheme whose only leakage is the number of attempts, and its simulator. -/
noncomputable abbrev S₀ := typed T.W (attempts T.W) T.Good
noncomputable abbrev X₀ := clientSim T.W T.Good

end Setting
end Sylvanite.Final
