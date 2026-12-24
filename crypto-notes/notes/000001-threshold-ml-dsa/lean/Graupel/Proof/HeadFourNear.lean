import Graupel.Proof.HeadFourBand
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head
open Finset Real
namespace Four

theorem hat_sub (D E : ℤ → ℝ) (k : ℕ) : hat (fun b => D b - E b) k = hat D k - hat E k := by
  simp only [hat_eq, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
theorem blur_sub (D E : ℤ → ℝ) (a : ℤ) : blur (fun b => D b - E b) a = blur D a - blur E a := mean_sub _ _
theorem model_per (b : ℤ) : model (b + P4) = model b := congrArg shape (Int.add_emod_right ..)

theorem squares_sub {t : ℕ} {D E : ℤ → ℝ} {ε : ℝ} (pos : ∀ a, 0 ≤ D a) (one : ∑ b ∈ range t, D b = 1)
    (small : ∀ a, |E a| ≤ ε) : ∑ b ∈ range t, (D b - E b) ^ 2 ≤ 1 + 2 * ε + t * ε ^ 2 := by
  have each (b : ℤ) : (D b - E b) ^ 2 ≤ D b ^ 2 + 2 * ε * D b + ε ^ 2 := by
    have h := abs_le.1 (small b)
    nlinarith [mul_le_mul_of_nonneg_left h.1 (pos b), sq_le_sq' h.1 h.2]
  refine (sum_le_sum fun (b : ℕ) _ => each b).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, one, sum_const, card_range, nsmul_eq_mul, mul_one]
  linarith [squares_le pos one]

def term (k : ℕ) : ℝ := (5 / 10 ^ 19 + ‖zed k‖ * (2 / 10 ^ 18 + lattice k)) * exp (-(1977 / 10 ^ 8 * (k : ℝ) ^ 2))
theorem lowSum_eq (h : LowSum) : term 0 + ∑ k ∈ range 1770, 2 * term (k + 1) ≤ 21 / 10 ^ 16 := by
  rw [LowSum, sum_range_succ', if_pos rfl, one_mul, add_comm] at h
  simp only [Nat.add_one_ne_zero, if_false] at h
  exact h
theorem term_ge (parts : Parts) (fall : Fall) (coin : Coin) (near : Model) {k : ℕ} (hk : k ≤ 1770) :
    ‖hat (fun b => coinLaw b - model b) k * smoothingTransform (angleOf k)‖ ≤ term k := by
  have h : ‖hat (fun b => coinLaw b - model b) k‖ ≤ 5 / 10 ^ 19 + ‖zed k‖ * (2 / 10 ^ 18 + lattice k) := by
    rw [hat_sub, parts.2.2.2.2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (zed k * poly beta (zed k)) _).trans ?_
    rw [norm_sub_rev _ (hat model k)]
    linarith [coin k hk, near.1 k hk]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul h (fall k hk) (abs_nonneg _) ((norm_nonneg _).trans h)
end Four
open Graupel.Proof.Head.Four

theorem near_of : Parts → Split → Cover → Fall → Coin → Model → LowSum → Near := by
  intro parts split cover fall coin near low ι S a hS apart
  have h := split (fun b => coinLaw b - model b) ι S a _ (fun b => by rw [parts.2.1, model_per]) apart cover
  have each (k : ℕ) (hk : k ≤ 1770) :
      |(hat (fun b => coinLaw b - model b) k * smoothingTransform (angleOf k) * chars S a k).re| ≤ term k * #S :=
    (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans (mul_le_mul (term_ge parts fall coin near hk)
      (chars_le S a k) (norm_nonneg _) ((norm_nonneg _).trans (term_ge parts fall coin near hk))))
  have first := each 0 (by norm_num)
  rw [Rhat_zero, chars_zero, Complex.ofReal_one, mul_one, ← Complex.ofReal_natCast, Complex.re_mul_ofReal] at first
  have rest : |∑ k ∈ range 1770, 2 * (hat (fun b => coinLaw b - model b) (k + 1) * smoothingTransform (angleOf (k + 1)) *
      ∑ i ∈ S, cis (-(angleOf (k + 1) * a i))).re| ≤ (∑ k ∈ range 1770, 2 * term (k + 1)) * #S := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_two, mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (each (k + 1) (mem_range.1 hk)) zero_le_two
  have n0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have n : (#S : ℝ) ≤ 2944 := by exact_mod_cast hS
  have band := (abs_add_le _ _).trans ((add_le_add first rest).trans ((add_mul _ _ _).symm.trans_le
    (mul_le_mul (lowSum_eq low) n n0 (by norm_num))))
  have t : (P4 : ℝ) = 349707832321 := by rw [tt_eq]; norm_num
  have root : √(∑ b ∈ range P4, (coinLaw b - model b) ^ 2) ≤ 1001 / 1000 :=
    sqrt_le_iff.2 ⟨by norm_num, (squares_sub parts.2.2.1 parts.2.2.2.1 near.2).trans (by rw [t]; norm_num)⟩
  have count : √(#S : ℝ) ≤ 543 / 10 := sqrt_le_iff.2 ⟨by norm_num, n.trans (by norm_num)⟩
  have high := h.trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul count root (sqrt_nonneg _) (by norm_num)) (by norm_num)))
  simp only [blur_sub, ← parts.1] at high
  rw [t] at high
  generalize (hat (fun b => coinLaw b - model b) 0).re * #S + _ = z at band high
  generalize ∑ i ∈ S, (noiseChance (a i) - blur model (a i)) = s at high ⊢
  rw [abs_le] at band high ⊢
  constructor <;> linarith [band.1, band.2, high.1, high.2]
end Graupel.Proof.Head
