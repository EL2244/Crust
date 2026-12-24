import Sylvanite.Spec.Code.SampleSuites
import Sylvanite.Gen.Suites
import Sylvanite.Proof.Impl.SampleGauss
import Sylvanite.Proof.Math.Sample.Total
/-!
The sampler calls of the suites P192T, V192, V192T and B192 meet the side conditions, with a bound on `attemptUnits`,
the total distance over one Blind attempt.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Sample
open Sylvanite.Sample Sylvanite.Spec.Sample

/-- The sum of the distances over the Gaussian calls of one Blind attempt, in units of 2^-116. -/
def attemptUnits (S : params.Suite) : ℕ :=
  S.cts.val * (2 * gaussUnits (steps S.lad_r) (S.n.val * S.deg.val) +
    gaussUnits (steps S.lad_w) (S.m.val * S.deg.val) +
    S.tau.val * cosetUnits (steps S.lad_beta) (S.m.val * S.deg.val)) +
  gaussUnits (steps S.lad_y1) S.j1.val + gaussUnits (steps S.lad_y2) S.j2.val

theorem P192T_samplers : samplersOk suites.P192T = true ∧ attemptUnits suites.P192T ≤ 2 ^ 16 := by
  unfold suites.P192T; decide +kernel
theorem V192_samplers : samplersOk suites.V192 = true ∧ attemptUnits suites.V192 ≤ 2 ^ 18 := by
  unfold suites.V192; decide +kernel
theorem V192T_samplers : samplersOk suites.V192T = true ∧ attemptUnits suites.V192T ≤ 2 ^ 19 := by
  unfold suites.V192T; decide +kernel
theorem B192_samplers : samplersOk suites.B192 = true ∧ attemptUnits suites.B192 ≤ 2 ^ 21 := by
  unfold suites.B192; decide +kernel

end Sylvanite.Impl.Sample
