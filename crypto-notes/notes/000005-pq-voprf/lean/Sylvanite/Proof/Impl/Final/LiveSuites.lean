import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Final.Live
import Sylvanite.Proof.Impl.Api
import Sylvanite.Proof.Math.Live.EndSuites
import Meta.Num
/-! Liveness and correctness of api.rs with a random function as its hash. -/
open MeasureTheory ENNReal sylvanite_core
namespace Sylvanite.Impl.Code
open Final Bridge Suites
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- **Correctness** of the public API in a verifiable suite. A panic counts as a failure. -/
protected theorem _root_.Sylvanite.SuiteId.api_honest (s : SuiteId) (hv : s.verifiable) (twice) {A} {q T : ℕ} (hq : ∀ s' pk, (A s' pk).QBound q) (hT : q + 2 ^ 42 ≤ T) :
    ∫⁻ O, ((code s.rust.id twice (scheme s.setting.W (attempts s.setting.W) s.setting.Good s.setting.β) O).honest (Allowed s.P.nMain s.tagged) A).eval O false ∂randomFn (RB Bytes Block)
      ≤ 1 / 2 ^ s.runBits + 1 / 2 ^ s.blindBits + (q + 128 : ℕ) * (2 ^ num(digestBits))⁻¹ + T ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231 :=
  (CodeRefines.honest_rom (codeRefines_of fun O => @SuiteId.code_of O (.oracle O) s (@SuiteId.api O (.oracle O) s) _) ..).trans_le
    ((s.correctness hq hT).trans_eq (by rw [show s.tagBits = num(digestBits) by cases s <;> first | exact absurd hv (by decide) | rfl]))

end Sylvanite.Impl.Code
