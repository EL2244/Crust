import Graupel.Proof.Figures.Normal
noncomputable section
namespace Graupel.Proof.Figures
open Classical Real MeasureTheory ProbabilityTheory
open Common.Gauss (rho theta)
open scoped ENNReal NNReal

theorem rho_mul {σ τ B : ℝ} (h a y : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (e : B ^ 2 = h ^ 2 * σ ^ 2 + τ ^ 2) :
    rho σ a * rho τ (y - h * a) = rho B y * rho (σ * τ / B) (a - h * σ ^ 2 * y / B ^ 2) := by
  unfold rho
  rw [← exp_add, ← exp_add, div_pow, e]; congr 1
  have : 0 < h ^ 2 * σ ^ 2 + τ ^ 2 := by positivity
  field_simp; ring

variable {σ τ B h : ℝ}

theorem dens_one (hB : 0 < B) (c : ℝ) : ∫⁻ y, ENNReal.ofReal (dens B (y - c)) = 1 := by
  simpa [nv_const] using (nv_shift hB c (f := fun _ => 1) measurable_const).symm
theorem dens_conv {r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hB : 0 < B) (e : B ^ 2 = τ ^ 2 + r ^ 2) (k : ℝ) :
    nv τ (fun x => .ofReal (dens r (k - x))) = .ofReal (dens B k) := by
  rw [nv_dens hτ (f := fun x => .ofReal (dens r (k - x))) ((measurable_dens r).comp (by fun_prop)).ennreal_ofReal]
  have : ∀ x, ENNReal.ofReal (dens τ x) * .ofReal (dens r (k - x)) =
      .ofReal (dens B k) * .ofReal (dens (τ * r / B) (x - 1 * τ ^ 2 * k / B ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (dens_pos hτ _).le, ← ENNReal.ofReal_mul (dens_pos hB _).le, dens, dens, dens, dens,
      div_mul_div_comm, div_mul_div_comm, ← rho_mul 1 x k hτ hr (by rw [e]; ring), one_mul]
    congr 2; field_simp
  simp only [this]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dens_one (by positivity), mul_one]
end Graupel.Proof.Figures
