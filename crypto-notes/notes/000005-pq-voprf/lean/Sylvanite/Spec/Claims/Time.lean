import Sylvanite.Spec.Suite
import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Cost.Sharp
import Sylvanite.Spec.Leak.ExtraClaims
import Sylvanite.Spec.Lemmas.Code.ReduceShown
import Sylvanite.Spec.Math.Cost.MidInst
import Sylvanite.TCB.Traces.Decl
import Sylvanite.Spec.Leak.Data
import Sylvanite.Gen.Reduce.Consts
/-! What the claims on running time need to know of a suite. -/
open ENNReal
namespace Sylvanite.Claim
open Cost sylvanite_reduce

/-- The constants of code/reduce for a kind of challenge and a column, with the table of the Gaussian sampler. -/
def _root_.Sylvanite.SuiteId.conf : SuiteId → ℕ → ℕ → omu.Conf
  | .P192T => confOf consts.GAUSS_P192T consts.GAUSS_B_P192T
  | .V192 => confOf consts.GAUSS_V192 consts.GAUSS_B_V192
  | .V192T => confOf consts.GAUSS_V192T consts.GAUSS_B_V192T
  | .B192 => confOf consts.GAUSS_B192 consts.GAUSS_B_B192

namespace Row
variable (S : Row)

/-- The prices of the machines (Spec/Cost/Sharp.lean): `.tagged` for suites with tags, `.plain` otherwise. -/
abbrev rates : Rates := bif S.tagged then .tagged else .plain
end Row
end Sylvanite.Claim
