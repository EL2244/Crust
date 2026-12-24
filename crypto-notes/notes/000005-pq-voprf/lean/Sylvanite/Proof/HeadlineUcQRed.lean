import Sylvanite.Proof.Math.Uc.QRMain
import Sylvanite.Proof.Math.Leak.QAimOps
import Sylvanite.Proof.Math.Quantum.ListSuites
import Sylvanite.Proof.Math.Uc.ThinRuns
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
open ENNReal
namespace Sylvanite.Headline
open Final Final.Uc Suites Quantum
set_option maxRecDepth 8000
variable {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

/-- What the counts mean for the algorithms: PRF queries, tables and operations. -/
theorem uc_red_runs : type_of% @MProg.runs := @MProg.runs
end Sylvanite.Headline
