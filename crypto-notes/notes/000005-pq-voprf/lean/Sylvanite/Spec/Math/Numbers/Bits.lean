import Sylvanite.Spec.Math.Nizk.NumCheck
import Sylvanite.Spec.Math.Privacy.Numeric
import Sylvanite.Spec.Math.Renyi.Mask
import Sylvanite.Spec.Lemmas.Math.Projection.Main
import Sylvanite.Spec.Math.Sample.Total
/-! Bounds of the form `x ≤ 2^(-t/10)`. -/
open ENNReal
namespace Sylvanite.Numbers
open Privacy Sample Spec.Sample Math.Renyi Nizk

/-- `x ≤ 2^(-t/10)`: the table entry `-t/10` bounds `log2 x`. -/
def Le2 (x : ℝ≥0∞) (t : ℕ) : Prop := x ≤ 2 ^ (-(t : ℝ) / 10)

end Sylvanite.Numbers
