import Sylvanite.Spec.Final.Data
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Lemmas.Math.Final.ClientClosed
import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Spec.Lemmas.Math.Final.Kdf
/-! `Setting.data`: the data of a suite, from a setting and a setup. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Suites
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Setting
variable (T : Setting C N) (setup : (C.suite N).OmuAdv → (C.suite N).Setup)

noncomputable def data : Data C N := ⟨T.W, T.Good, T.β, setup⟩

end Setting
end Sylvanite.Final
