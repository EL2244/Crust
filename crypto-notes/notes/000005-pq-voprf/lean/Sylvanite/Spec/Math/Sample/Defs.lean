import Sylvanite.Spec.Lemmas.Math.Sample.Prob
import Sylvanite.Spec.Lemmas.Math.Projection.Theta
/-! Widths, error terms and the ideal laws that the samplers are compared with. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample

/-- The base width: exp(-π x² / s0²) = (2045/2048)^(x²). -/
noncomputable def s0 : ℝ := √(Real.pi / Real.log (2048 / 2045))

/-- The width that a ladder reaches. -/
noncomputable def width (l : Ladder) : ℝ := s0 * √(l.W : ℝ)

/-- Bound on the chance that `m` base samples need more than the 16 pooled magnitudes. -/
noncomputable def overflow (m : ℕ) : ℝ≥0∞ := m.choose 17 * (549 / 2 ^ 31) ^ 17

/-- The centred binomial law: two fair bits minus two fair bits. -/
noncomputable def cbd2Law : PMF ℤ :=
  (PMF.uniformOfFintype (Fin 4 → Bool)).map fun b =>
    ((b 0).toNat : ℤ) + (b 1).toNat - (b 2).toNat - (b 3).toNat

end Sylvanite.Sample
