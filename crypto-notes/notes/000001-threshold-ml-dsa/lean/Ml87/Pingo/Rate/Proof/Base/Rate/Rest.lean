import Ml87.Pingo.Rate.Proof.Base.Common.Tools.SpectrumTail
-- A copy of `Pingo.Rate.Proof.Rest`, cut to what is used here.
/-! # One rest: scaling of tilt bounds, and certificates -/
noncomputable section
namespace Pingo.Rate
open Finset Real Common Common.Spectrum
open scoped ENNReal

theorem scale_mgf {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {a b μ k : ℝ} {C : ℝ≥0∞} (hk : 0 < k) (h : Mgf P s a b (μ * k) C) :
    Mgf P (fun x j => k * s x j) (k * a) (k * b) μ C := fun l hl => by
  have := h (fun j => l j * k) fun j => ⟨by nlinarith [(hl j).1], by linarith [(hl j).2.1], by linarith [(hl j).2.2]⟩
  simpa only [gen, mul_assoc] using this

theorem stat_mul (τ A : ℝ) {c : ℝ} (hc : 0 ≤ c) (v : Fin 128 → ℝ) : stat τ A (fun j => c * v j) = c * stat τ A v := by
  simp only [stat, ← mul_sum, mul_div_assoc, ← mul_sub, mul_pow]
  rw [sqrt_mul (sq_nonneg _), sqrt_sq hc]; ring

/-- A certificate for one rest: the tilt, the level and the shells, for energies at the scale `k`. -/
structure Cert where (k μ q : ℚ) (first : Shell) (later : List Shell) (last : ℚ × ℚ) (ε : ℚ)
end Pingo.Rate
