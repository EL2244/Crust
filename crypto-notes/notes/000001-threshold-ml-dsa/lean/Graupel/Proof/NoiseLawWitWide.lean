import Graupel.Proof.NoiseRuleSpec
noncomputable section
namespace Graupel.Proof.Noise.Law
open Classical Finset Graupel.Proof.Rows

theorem rms_const (hC : Card) {f : ℂ → ℝ} {c : ℝ} (h : ∀ z ∈ points, f z = c) (pos : 0 ≤ c) : rms f = c := by
  rw [rms, sum_congr rfl fun z hz => by rw [h z hz], sum_const, hC.2.2.1, nsmul_eq_mul,
    show ((256 : ℕ) : ℝ) * c ^ 2 / 256 = c ^ 2 by push_cast; ring, Real.sqrt_sq pos]
end Graupel.Proof.Noise.Law
