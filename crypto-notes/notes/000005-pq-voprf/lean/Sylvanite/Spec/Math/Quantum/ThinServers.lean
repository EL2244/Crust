import Sylvanite.Spec.Math.Quantum.QServers
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Math.Final.SecureSuites
import Sylvanite.Spec.Math.Quantum.LazyInst
/-! The fixed parts of a reduction of the form `Thin` over the bridge of a setting. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum Seeding Sylvanite.Cost
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)) (E : (C.suite N).cl.Thin)
  (Y : Parts (C.suite N)) (c : List Word → Comp Bytes (RB Bytes Block) Bool)
  (pub : P.MatA → P.PubMat → U (C.suite N) (Option (C.suite N).Pub))
/-- The fixed parts over the bridge of `T`. -/
@[reducible] noncomputable def Setting.thin : Thin C N := ⟨T.β, ρ, E, Y, c, pub⟩

end Sylvanite.Final
