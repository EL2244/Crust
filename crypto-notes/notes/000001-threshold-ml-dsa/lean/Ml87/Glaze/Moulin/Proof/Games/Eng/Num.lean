import Ml87.Glaze.Moulin.Proof.Games.Eng.Join
-- A copy of `Moulin.Proof.Games.Eng.Num`, cut to what is used here, with no constant changed.
open Common Common.Gauss Moulin.Sampler

noncomputable section
namespace Shared.Games.Engine
open Finset Real

def T (y : ℝ) : ℝ := ∑ i ∈ range 14, y ^ i / i.factorial

theorem exp_neg_le {x y a : ℝ} (j : ℕ) (hy : 0 ≤ y) (h : j * 0.6931471808 + y ≤ x) (ha : 1 ≤ a * (2 ^ j * T y)) :
    exp (-x) ≤ a := by
  have h2 := Real.log_two_lt_d9
  have hT : T y ≤ exp y := Real.sum_le_exp_of_nonneg hy 14
  have T0 : 0 ≤ T y := sum_nonneg fun i _ => by positivity
  have hx : 2 ^ j * T y ≤ exp x := by
    calc _ ≤ exp (j * log 2) * exp y := by rw [exp_nat_mul, exp_log (by norm_num)]; gcongr
      _ ≤ _ := by
        rw [← exp_add]; apply exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α := ℝ) j)]
  have a0 : 0 ≤ a := by
    by_contra h0
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 ^ j by positivity) T0]
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  exact ha.trans (by gcongr)

theorem le_rpow {e y : ℝ} (j : ℕ) (hy : 0 ≤ y) (he : e ≤ j) (h : y ≤ (j - e) * 0.6931471803) :
    T y / 2 ^ j ≤ 2 ^ (-e) := by
  have h2 := Real.log_two_gt_d9
  have hT : T y ≤ exp y := Real.sum_le_exp_of_nonneg hy 14
  rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
    Real.rpow_def_of_pos (by norm_num)]
  exact hT.trans (exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 he)]))

theorem root_mem : 2.50662 ≤ √(2 * π) ∧ √(2 * π) ≤ 2.50663 :=
  ⟨Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d6]), Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩⟩

theorem Z_le {s : ℝ} {K : ℕ} (hs : 3 ≤ s) : Z s K ≤ 2.5067 * s := by
  have t := (theta_mem (a := 3) (by norm_num) hs 0).2
  have d := delta_three; have d0 := delta_nonneg 3; have q := root_mem.2
  have h : 0 ≤ ∑' j : ℕ, r s (j + (K + 1)) := tsum_nonneg fun j => (r_pos _).le
  have : s * √(2 * π) * (1 + Gauss.delta 3) ≤ s * 2.50663 * (1 + 1 / 2 ^ 255) := by gcongr
  linarith [theta_eq (K := K) (show 0 < s by linarith)]

theorem D_le {s a ρ : ℝ} {K n : ℕ} (hs : 3 ≤ s) (ha : r s (K + 1) ≤ a) (ha' : a ≤ 1 / 10 ^ 6)
    (hρ : exp (-(2 * K + 3) / (2 * s ^ 2)) ≤ ρ) (hρ' : ρ ≤ 1 / 2) :
    D s K n ≤ (1 + 2 * a / (1 - ρ) / (2.5066 * s)) * (1 + 2 * K * (2.5067 * s) / 256 ^ n) := by
  have s0 : 0 < s := by linarith
  have q1 := root_mem.1
  have t1 := (theta_mem (a := 3) (by norm_num) hs 0).1
  have d := delta_three
  have hr := r_pos (s := s) (K + 1)
  have hq := sub_pos.2 (ratio_lt (K := K) s0)
  have h1 : r s (K + 1) / (1 - exp (-(2 * K + 3) / (2 * s ^ 2))) ≤ a / (1 - ρ) := by
    gcongr <;> linarith
  have h2 : a / (1 - ρ) ≤ 2 / 10 ^ 6 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 := tail_le (K := K) s0
  have e := theta_eq (K := K) s0
  have lo : 2.5066 * s ≤ Z s K := by
    have : s * 2.50662 * (1 - 1 / 2 ^ 255) ≤ s * √(2 * π) * (1 - Gauss.delta 3) := by gcongr
    linarith
  have hi := Z_le (K := K) hs
  have hZ := one_le_Z (s := s) (K := K)
  have a0 : 0 ≤ a / (1 - ρ) := le_trans (by positivity) h1
  unfold D
  rw [mul_div_assoc 2, mul_div_assoc 2 a]
  gcongr

theorem J_le {a e : ℝ} (ha : 1 ≤ a) (he : e ≤ 200) (he0 : 0 ≤ e)
    (h : (e + 1.005) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * a ^ 2) : J a ≤ 1 + 2 ^ (-e) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_two_gt_d9
  have a2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have hd : Gauss.delta a ≤ 2 ^ (-(e + 0.005)) := by
    apply delta_le_rpow (by linarith) <;> nlinarith
  have e1 : (2 : ℝ) ^ (-e) = 2 ^ (-(e + 0.005)) * exp (log 2 * 0.005) := by
    rw [← Real.rpow_def_of_pos (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  have e2 : 1 / 2 ^ 201 ≤ (2 : ℝ) ^ (-(e + 0.005)) := by
    calc (1 / 2 ^ 201 : ℝ) = 2 ^ (-(201 : ℝ)) := by rw [Real.rpow_neg (by norm_num), one_div]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e3 : 1.003 ≤ exp (log 2 * 0.005) := by linarith [add_one_le_exp (log 2 * 0.005)]
  unfold J; rw [delta_eq, e1]
  nlinarith

theorem wide_le : D 13.2 155 16 ≤ 1 + 2 ^ (-104.04 : ℝ) := by
  refine (D_le (a := 0.59454 / 2 ^ 100) (ρ := 0.40732) (by norm_num) ?_ (by norm_num) ?_ (by norm_num)).trans ?_
  · rw [r, neg_div]
    exact exp_neg_le (y := 0.51999) 100 (by norm_num) (by norm_num) (by norm_num [T, sum_range_succ, Nat.factorial])
  · rw [neg_div]
    exact exp_neg_le (y := 0.89818) 0 (by norm_num) (by norm_num) (by norm_num [T, sum_range_succ, Nat.factorial])
  · refine le_trans ?_ (add_le_add_right (le_rpow (y := 0.6654) 105 (by norm_num) (by norm_num) (by norm_num)) 1)
    norm_num [T, sum_range_succ, Nat.factorial]

theorem small_le : D 4.2 48 16 ≤ 1 + 2 ^ (-100.48 : ℝ) := by
  refine (D_le (a := 0.88065 / 2 ^ 98) (ρ := 0.06045) (by norm_num) ?_ (by norm_num) ?_ (by norm_num)).trans ?_
  · rw [r, neg_div]
    exact exp_neg_le (y := 0.12713) 98 (by norm_num) (by norm_num) (by norm_num [T, sum_range_succ, Nat.factorial])
  · rw [neg_div]
    exact exp_neg_le (y := 0.0335) 4 (by norm_num) (by norm_num) (by norm_num [T, sum_range_succ, Nat.factorial])
  · refine le_trans ?_ (add_le_add_right (le_rpow (y := 0.36043) 101 (by norm_num) (by norm_num) (by norm_num)) 1)
    norm_num [T, sum_range_succ, Nat.factorial]

theorem constants : Constants :=
  ⟨wide_le, small_le, J_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Shared.Games.Engine
