import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.ThinServers
import Sylvanite.Spec.Math.Quantum.PubSuites
/-! The fixed parts of the reductions for each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum Seeding Sylvanite.Cost
set_option maxRecDepth 8000
/-- The `Final.Thin` of suite `s`, which does not depend on the adversary. `pk` chooses among preimages for the extractor. -/
protected noncomputable abbrev _root_.Sylvanite.SuiteId.thinParts (s : SuiteId) (pk : s.cl.Picks) :=
  s.setting.thin (lazyTyped s.setting.β) (s.clOk.thin _ s.clNorms s.numA.thr pk) s.parts s.tryL s.pubL

end Sylvanite.Suites
