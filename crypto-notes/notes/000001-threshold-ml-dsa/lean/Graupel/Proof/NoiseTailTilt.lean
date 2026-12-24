import Graupel.Proof.NoiseTailBessel
import Graupel.Proof.NoiseTailHeavy
open Common
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Real Graupel.Proof.Rows
open Graupel.Proof.Games
open scoped ENNReal Nat

def growth (x : ℝ) : ℝ := x / 32 + 0.0022 * x ^ 2
theorem exp_le_ten {t : ℝ} (h : |t| ≤ 5) : exp t ≤ ∑ m ∈ range 10, t ^ m / m ! + t ^ 10 / 10! * 2 := by
  have := Complex.exp_bound' (x := t) (n := 10) (by rw [Complex.norm_real, Real.norm_eq_abs]; push_cast; linarith)
  rw [Complex.norm_real, Real.norm_eq_abs, (by decide : Even 10).pow_abs] at this
  have e : Complex.exp t - ∑ m ∈ range 10, (t : ℂ) ^ m / m ! = (exp t - ∑ m ∈ range 10, t ^ m / m ! : ℝ) := by push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at this
  linarith [le_abs_self (exp t - ∑ m ∈ range 10, t ^ m / m !)]
theorem sparse_tilt {t : ℝ} (h : |t| ≤ 5) : mean sparseTernary (fun z => .ofReal (exp (t * z))) ≤ .ofReal (exp (growth (t ^ 2))) := by
  rw [mean_sparse (f := fun z => exp (t * z)) fun _ => (exp_pos _).le]
  have a := exp_le_ten h
  have b := exp_le_ten (t := -t) (by rwa [abs_neg])
  have pos := sq_nonneg t
  have c := sum_le_exp_of_nonneg (x := growth (t ^ 2)) (by unfold growth; positivity) 5
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ c)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, growth] at a b ⊢
  push_cast at a b ⊢
  simp only [mul_zero, exp_zero, mul_one, mul_neg]
  obtain ⟨x, hx⟩ : ∃ x, x = t ^ 2 := ⟨_, rfl⟩
  have e : (exp t + exp (-t)) / 32 ≤ (2 + x + x ^ 2 / 12 + x ^ 3 / 360 + x ^ 4 / 20160 + x ^ 5 / 907200) / 32 := by
    rw [hx]; linarith
  rw [← hx] at pos ⊢
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - 4)), pow_nonneg pos 2, pow_nonneg pos 4, pow_nonneg pos 5,
    pow_nonneg pos 6, pow_nonneg pos 7, pow_nonneg pos 8]
theorem parts_tilt (c : Fin 4 → Fin 15360 → ℝ) (h : ∀ a k, |c a k| ≤ 5) :
    mean (partsOf sparseTernary) (fun v => .ofReal (exp (∑ a, ∑ k, c a k * v a k))) ≤ .ofReal (exp (∑ a, ∑ k, growth (c a k ^ 2))) := by
  simp only [exp_sum, fun f : Fin 4 → Fin 15360 → ℝ => ENNReal.ofReal_prod_of_nonneg (s := univ)
    (f := fun a => ∏ k, exp (f a k)) fun _ _ => prod_nonneg fun _ _ => (exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [mean_parts sparseTernary fun a k z => .ofReal (exp (c a k * z))]
  exact prod_le_prod' fun a _ => prod_le_prod' fun k _ => sparse_tilt (h a k)
theorem growth_le (x : ℝ) {y : ℝ} (hy : y ^ 2 ≤ 1) : growth (x * y ^ 2) ≤ y ^ 2 * growth x := by
  have := mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg x) (sq_nonneg y))
  unfold growth; nlinarith
theorem re_sq {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 = 1 / 2 + (z ^ 2).re / 2 := by
  have := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at this
  rw [sq z, Complex.mul_re]; linarith
theorem re_sq_le {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, ← h]; exact Complex.abs_re_le_norm z

def besselQ (d : ℕ) (y : ℚ) : ℚ := ∑ m ∈ range (d + 1), y ^ m / (m ! : ℚ) ^ 2
theorem bessel_cast (d : ℕ) (y : ℚ) : bessel d y = besselQ d y := by simp [bessel, besselQ]
def expQ (n : ℕ) : ℚ := (27182818286 / 10 ^ 10) ^ (n / 1000) * (10010005003 / 10 ^ 10) ^ (n % 1000)
theorem exp_le_cast {x : ℝ} (n : ℕ) (h : x ≤ n / 1000) : exp x ≤ expQ n := by
  have small : exp (1 / 1000) ≤ 10010005003 / 10 ^ 10 :=
    (exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num)).trans (by simp [sum_range_succ, Nat.factorial]; norm_num)
  have e : (n : ℝ) / 1000 = (n / 1000 : ℕ) * 1 + (n % 1000 : ℕ) * (1 / 1000) := by
    conv_lhs => rw [← Nat.div_add_mod n 1000]
    push_cast; ring
  refine (exp_le_exp.2 h).trans ?_
  rw [e, exp_add, exp_nat_mul, exp_nat_mul, expQ]
  push_cast
  exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _)
    (pow_le_pow_left₀ (exp_pos _).le small _) (by positivity) (by positivity)
theorem union_le {L y : ℝ} (N n d k : ℕ) (q : ℚ) (hL : L ≤ n / 1000) (hq : 0 ≤ q) (hy : q ≤ y)
    (check : N * expQ n * 2 ^ k ≤ besselQ d q) :
    (N : ℝ≥0∞) * .ofReal (exp L / bessel d y) ≤ .ofReal (1 / 2 ^ k) := by
  have q0 : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have B := one_pos.trans_le (one_le_bessel d (q0.trans hy))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_div_iff₀ B (by positivity), one_mul]
  refine le_trans ?_ ((bessel_cast d q).ge.trans (bessel_mono d q0 hy))
  refine le_trans ?_ (show (N * expQ n * 2 ^ k : ℝ) ≤ besselQ d q by exact_mod_cast check)
  gcongr
  exact exp_le_cast n hL
end Graupel.Proof.Noise.Tail
