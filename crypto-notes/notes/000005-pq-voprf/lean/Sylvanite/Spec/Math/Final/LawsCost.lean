import Sylvanite.Spec.Math.Final.Setting
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Final.RedEcho
/-!
Abbreviations for a setting: the scheme `sch` with the attempts leakage, its client simulator `sim`, and its last step
`lst`.
-/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Bridge Consts Nizk
open Sylvanite.Comp hiding pure

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
namespace Setting
variable (T : Setting C N)
noncomputable abbrev sch := typed T.W (attempts T.W) T.Good
noncomputable abbrev sim := clientSim T.W T.Good
noncomputable abbrev lst := lastT T.W T.Good

end Setting

end Sylvanite.Final
