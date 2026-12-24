import Moulin.Proof.Gauss.Core.Renyi
import Moulin.Proof.Gauss.Core.RenyiEach
import Moulin.Proof.Gauss.Numbers.NormalGrid
import Moulin.Proof.Lines.Chain.MoveNum
open Common.Hop Shared.Gauss.Numbers
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move
open Classical Finset Function Shared.Games Common Shared.Gauss.Core
open Common.Gauss (rho theta)
open scoped ENNReal

theorem xp_sum {ι : Type} (t : Finset ι) (f : ι → ℝ) : xp (∑ i ∈ t, f i) = ∏ i ∈ t, xp (f i) := by
  rw [xp, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
theorem gauss_neg {s : ℝ} (hs : s ≠ 0) (x : ℤ) : gauss s 0 (-x) = gauss s 0 x := by
  rw [Gauss.gauss_apply hs, Gauss.gauss_apply hs]; unfold rho; push_cast; ring_nf
theorem map_add_apply {s : ℝ} (c x : ℤ) : ((gauss s).map (c + ·)) x = gauss s 0 (x - c) := by
  rw [PMF.map_apply, tsum_eq_single (x - c)]
  · simp
  · intro y hy; rw [if_neg]; omega
theorem map_sub_apply {s : ℝ} (hs : s ≠ 0) (c x : ℤ) : ((gauss s).map (c - ·)) x = gauss s 0 (x - c) := by
  rw [PMF.map_apply, tsum_eq_single (c - x)]
  · rw [if_pos (by ring), ← gauss_neg hs]; congr 1; ring
  · intro y hy; rw [if_neg]; omega
variable {s a : ℝ}
theorem moment_gauss (hs : 0 < s) (μ : ℤ) {P : PMF ℤ} (hP : ∀ x, P x = gauss s 0 (x - μ)) :
    moment a P (gauss s) 1 ≤ xp (a * (a - 1) * (μ : ℝ) ^ 2 / (2 * s ^ 2)) := by
  have t0 := Gauss.theta_pos hs 0
  set E := a * (a - 1) * (μ : ℝ) ^ 2 / (2 * s ^ 2)
  have sq (x : ℤ) : rho s (((x - μ : ℤ) : ℝ) - 0) ^ a * rho s ((x : ℝ) - 0) ^ (1 - a) =
      Real.exp E * rho s ((x : ℝ) - a * μ) := by
    unfold rho; rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1
    simp only [E]; push_cast; field_simp; ring
  have term (x : ℤ) : P x ^ a * gauss s 0 x ^ (1 - a) * (1 : ℤ → ℝ≥0∞) x =
      .ofReal (Real.exp E / theta s 0 * rho s ((x : ℝ) - a * μ)) := by
    have r1 := Gauss.rho_pos s (((x - μ : ℤ) : ℝ) - 0)
    have r2 := Gauss.rho_pos s ((x : ℝ) - 0)
    rw [hP, Gauss.gauss_apply hs.ne', Gauss.gauss_apply hs.ne', Pi.one_apply, mul_one, ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow r1.le t0.le, Real.div_rpow r2.le t0.le, div_mul_div_comm, sq,
      ← Real.rpow_add t0, show a + (1 - a) = 1 by ring, Real.rpow_one]
    ring
  unfold moment
  rw [tsum_congr term, tsum_rho hs (div_nonneg (Real.exp_pos _).le t0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ t0]
  exact mul_le_mul_of_nonneg_left (theta_le_zero hs _) (Real.exp_pos _).le
theorem moment_each_gauss (hs : 0 < s) (ha : 1 < a) {n : ℕ} (μ : Fin n → ℤ) {P : Fin n → PMF ℤ}
    (hP : ∀ i x, P i x = gauss s 0 (x - μ i)) :
    moment a (each n P) (each n fun _ => gauss s) 1 ≤ xp (a * (a - 1) * (∑ i, (μ i : ℝ) ^ 2) / (2 * s ^ 2)) := by
  refine (Moment.moment_each ha n P _).trans ((Finset.prod_le_prod' fun i _ => moment_gauss hs (μ i) (hP i)).trans
    (le_of_eq ?_))
  rw [← xp_sum, Finset.mul_sum, Finset.sum_div]
theorem moment_sub (ha : 1 < a) {n : ℕ} (s1 : Fin n → ℤ) :
    moment a ((each n fun _ => gauss sW).map fun x => s1 - x) (each n fun _ => gauss sW) 1 ≤
      xp (lam a * ∑ i, (s1 i : ℝ) ^ 2) := by
  have e : ((each n fun _ => gauss sW).map fun x => s1 - x) = each n fun i => (gauss sW).map (s1 i - ·) := by
    rw [each_pmf_map]; rfl
  rw [e]
  refine (moment_each_gauss sW_pos ha s1 fun i x => map_sub_apply sW_pos.ne' _ _).trans (le_of_eq ?_)
  unfold lam; congr 1; ring
theorem moment_add (ha : 1 < a) {n : ℕ} (μ : Fin n → ℤ) :
    moment a ((each n fun _ => gauss sW).map fun x => μ + x) (each n fun _ => gauss sW) 1 ≤
      xp (lam a * ∑ i, (μ i : ℝ) ^ 2) := by
  have e : ((each n fun _ => gauss sW).map fun x => μ + x) = each n fun i => (gauss sW).map (μ i + ·) := by
    rw [each_pmf_map]; rfl
  rw [e]
  refine (moment_each_gauss sW_pos ha μ fun i x => map_add_apply _ _).trans (le_of_eq ?_)
  unfold lam; congr 1; ring
end Moulin.Proof.Lines.Chain.Move
