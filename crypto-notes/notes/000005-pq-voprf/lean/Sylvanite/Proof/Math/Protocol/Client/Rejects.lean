import Sylvanite.Proof.Math.Protocol.Client.Game
import Sylvanite.Proof.Math.Protocol.Client.Exact
import Sylvanite.Proof.Math.Oracle.Budget
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-!
The error term `rejErr` of the check slots: one guess per allowed rejection, and a collision of digests among the
check hashes.
-/
open ENNReal
namespace Sylvanite.Suite
open Privacy Sylvanite.Comp
variable {S : Suite} (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA)

/-- One guess of the selectors or of a digest per rejection allowed, and a collision of digests
among `T` check hashes. -/
noncomputable def rejErr (S : Suite) (ε : ℝ≥0∞) (R T : ℕ) : ℝ≥0∞ :=
  R * (ε + (Fintype.card S.H.Dig : ℝ≥0∞)⁻¹) + (T : ℝ≥0∞) ^ 2 / (Fintype.card S.H.Dig : ℝ≥0∞)

end Sylvanite.Suite
