import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.SharpClaims
import Sylvanite.Proof.Math.Quantum.SharpSearch
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.PrfSuites
/-! Each suite's PRF kit `s.prfKit pk p` is `Calm` with bound `2 * (s.cl.μ + 3) + 1` and `s.cl.cv`. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.calm (s : SuiteId) (pk p) : (s.prfKit pk p).Calm (2 * (s.cl.μ + 3) + 1) s.cl.cv :=
  ⟨by cases s <;> decide +kernel, _, _, _, by cases s <;> decide +kernel, s.C.spare_warm s.cl s.key,
    s.C.spare_passes s.cl s.key,
    fun _ => s.C.qext_calm (k := s.key) _ _ s.clOk s.clNorms pk s.numA⟩
end Sylvanite.Suites
