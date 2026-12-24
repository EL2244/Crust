import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.PrfClaims
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Math.Final.SecureSuites
/-! The extractor, simulator and samplers for the QROM pseudorandomness reductions of each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum
set_option maxRecDepth 8000

/-- The extractor of the client proof, with any rules `pk`, `p` for choosing among preimages, and
the simulator and samplers of the classical reductions. -/
protected noncomputable def _root_.Sylvanite.SuiteId.prfKit (s : SuiteId) (pk : s.cl.Picks) (p : ∀ u, Pick (QPrf.Tri s.suite u)) :
    s.setting.PrfKit where
  X _ := s.clOk.qext _ _ _ s.clNorms s.numA.thr pk
  phys _ := s.clOk.qext_physical _ _ _ s.clNorms s.numA.thr pk
  pick := p
  π := ⟨fun _ => 0, [], 0, [], []⟩
  Xk := (s.setup fun _ _ => pure (Data.emptyTag, [])).X
  Y := (s.setup fun _ _ => pure (Data.emptyTag, [])).Z
  rs := (s.setup fun _ _ => pure (Data.emptyTag, [])).resample

end Sylvanite.Suites
