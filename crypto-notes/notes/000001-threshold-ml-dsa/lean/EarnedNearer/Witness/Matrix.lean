import EarnedNearer.Witness.MatrixClaims
import RimeCapped.Proof.Rows.SmoothSum
import Rime.Proof.Lemmas.Gaussian.HintGoodAvg2
/-! # The mean dual sum at 8 by 7 polynomials, at the variances 74,000,000 and 2,380,000 -/
namespace EarnedNearer.Witness
open Real Finset Common Common.Smoothing
open RimeCapped.Rows (SJ_le_short SJ_le_dual SJ_anti card_dual pow_sub_one_le eps_le_pow q_pos)
open Rime.Lemmas.GaussianHints.Good (avgB avg_epsM_le epsM_nonneg)

/-- Bounds for an ideal of j slots: on the sum of the first part over the size of the ideal, and on the sums of the second part less 1. -/
def firstBound (j : ℕ) : ℚ :=
  if j ≤ 63 then 2 / 464720000 ^ 128 else if j < 129 then 2 / 464720000 ^ 128 * q ^ 193 / q ^ (256 - j) else 2 / q ^ (256 - j)
def secondBound (j : ℕ) : ℚ := if j < 185 then (2172 ^ (256 - j) * 2) ^ 8 else 32 / 2 ^ 2000
def sumBound : ℚ := 30720 / 2 ^ 2000 + ((List.range 257).map fun j =>
  ((Nat.descFactorial 256 j / j.factorial : ℕ) : ℚ) * (secondBound j * firstBound j ^ 7)).sum
theorem sumBound_le : sumBound ≤ 1 / 2 ^ 1800 := by decide +kernel

theorem first_top {J : Finset (Fin 256)} (h : #J ≤ 63) :
    SJ (th (dualVar 74000000)) J ≤ 2 / 464720000 ^ 128 * (q : ℝ) ^ (256 - #J) := by
  have s : SJ (th 74000000) (J.image Fin.rev)ᶜ ≤ 1 + 2 / 2 ^ 1 :=
    SJ_le_short (r := 27000000000) (j := 193) (by norm_num) le_rfl (by decide +kernel) le_rfl (by norm_num) (by rw [card_dual]; omega)
  have c : (464720000 : ℝ) ^ 128 ≤ (2 * π * 74000000) ^ 128 := pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d2]) _
  have p : (0 : ℝ) < 464720000 ^ 128 := by positivity
  have := pow_pos q_pos (256 - #J)
  refine (SJ_le_dual (by norm_num) J).trans ?_
  generalize (464720000 : ℝ) ^ 128 = a at *
  calc _ ≤ (q : ℝ) ^ (256 - #J) / a * (1 + 2 / 2 ^ 1) :=
        mul_le_mul (div_le_div_of_nonneg_left this.le p c) s (by linarith [one_le_SJ (u := 74000000) (by norm_num) (J.image Fin.rev)ᶜ])
          (by positivity)
    _ = _ := by ring

theorem first_le (J : Finset (Fin 256)) : SJ (th (dualVar 74000000)) J / (q : ℝ) ^ (256 - #J) ≤ firstBound #J := by
  have p := pow_pos q_pos (256 - #J)
  unfold firstBound
  split_ifs with h1 h2
  · rw [div_le_iff₀ p, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]; exact first_top h1
  · obtain ⟨J₀, hs, hc⟩ := exists_subset_card_eq (show 63 ≤ #J by omega)
    have := (SJ_anti _ hs).trans (first_top hc.le)
    rw [hc] at this
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right this p.le
  · have u : dualVar 74000000 ≤ ((24100 : ℚ) : ℝ) := dualVar_le (by norm_num) (by norm_num) (by norm_num)
    have s : SJ (th (dualVar 74000000)) J ≤ 1 + 2 / 2 ^ 1 :=
      SJ_le_short (r := 9000000) (j := 129) (dualVar_pos (by norm_num)) u (by decide +kernel) le_rfl (by norm_num) (by omega)
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (s.trans_eq (by norm_num)) p.le

theorem second_le (J : Finset (Fin 256)) : SJ (th (dualVar 2380000)) J ^ 8 - 1 ≤ secondBound #J := by
  have u0 : 0 < dualVar 2380000 := dualVar_pos (by norm_num)
  have u : dualVar 2380000 ≤ ((750000 : ℚ) : ℝ) := dualVar_le (by norm_num) (by norm_num) (by norm_num)
  have o := one_le_SJ u0 J
  unfold secondBound
  split_ifs with h
  · have t := theta_le_P (U := 750000) (P0 := 2171) (by norm_num) (by norm_num) (by norm_num)
    have U0 : (0 : ℝ) < (750000 : ℚ) := by norm_num
    have w : th ((750000 : ℚ) : ℝ) 0 ^ #J ≤ 2 :=
      (th_pow_le U0 (by norm_num) (by omega)).trans (by exact_mod_cast (by decide +kernel : Wq ≤ 2))
    have s : SJ (th (dualVar 2380000)) J ≤ 2172 ^ (256 - #J) * 2 := ((SJ_mono u0 u J).trans (SJ_le_i U0 J)).trans
      (mul_le_mul (pow_le_pow_left₀ (theta_pos U0 0).le (t.trans (by norm_num)) _) w (pow_nonneg (th_nonneg _ _) _) (by positivity))
    rw [Rat.cast_pow, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
    linarith [pow_le_pow_left₀ (by linarith) s 8]
  · have s := SJ_le_short (r := 5000000000) (j := 185) (k := 2000) u0 u (by decide +kernel) (by norm_num) (by norm_num) (not_lt.1 h)
    have b : (2 : ℝ) ^ 4 ≤ 2 ^ 2000 := pow_le_pow_right₀ one_le_two (by norm_num)
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
    generalize (2 : ℝ) ^ 2000 = y at s b ⊢
    have y0 : 0 < y := by linarith
    refine (pow_sub_one_le (n := 8) (zero_le_one.trans o) s (div_nonneg zero_le_two y0.le) ?_).trans_eq (by push_cast; ring)
    rw [← mul_div_assoc, div_le_one y0]; push_cast; linarith

theorem zero_le : th (dualVar 74000000) 0 ^ (256 * 7) * th (dualVar 2380000) 0 ^ (256 * 8) - 1 ≤ 30720 / 2 ^ 2000 := by
  have key : ∀ v : ℝ, 200 ≤ v → 0 ≤ th (dualVar v) 0 ∧ th (dualVar v) 0 ≤ 1 + 4 / 2 ^ 2000 := fun v hv => by
    have v0 : 0 < v := by linarith
    refine ⟨th_nonneg _ _, ?_⟩
    rw [th_zero (dualVar_pos v0), dualVar_dualVar v0]
    exact add_le_add_right (eps_le_pow (by norm_num) (by push_cast; linarith)) 1
  obtain ⟨a0, a⟩ := key 74000000 (by norm_num)
  obtain ⟨b0, b⟩ := key 2380000 (by norm_num)
  have c : (2 : ℝ) ^ 14 ≤ 2 ^ 2000 := pow_le_pow_right₀ one_le_two (by norm_num)
  generalize (2 : ℝ) ^ 2000 = y at a b c ⊢
  have y0 : 0 < y := by linarith
  have gen : ∀ m n : ℕ, m + n = 3840 → th (dualVar 74000000) 0 ^ m * th (dualVar 2380000) 0 ^ n - 1 ≤ 30720 / y := fun m n h => by
    have d := mul_le_mul (pow_le_pow_left₀ a0 a m) (pow_le_pow_left₀ b0 b n) (pow_nonneg b0 n) (by positivity)
    have e := pow_sub_one_le (x := 1 + 4 / y) (y := 4 / y) (n := m + n) (by positivity) le_rfl (by positivity)
      (by rw [h, ← mul_div_assoc, div_le_one y0]; push_cast; linarith)
    rw [← pow_add] at d
    have f : (2 : ℝ) * ((m + n : ℕ) * (4 / y)) = 30720 / y := by rw [h]; push_cast; ring
    linarith
  exact gen (256 * 7) (256 * 8) rfl

theorem avgB_le : avgB 8 7 (th (dualVar 74000000)) (th (dualVar 2380000)) ≤ 1 / 2 ^ 1800 := by
  have t := (Rat.cast_le (K := ℝ)).2 sumBound_le
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at t
  refine le_trans ?_ t
  unfold avgB sumBound
  rw [sum_map_range, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat]
  refine add_le_add zero_le ?_
  have key : ∀ J : Finset (Fin 256),
      0 ≤ (SJ (th (dualVar 2380000)) J ^ 8 - 1) * (SJ (th (dualVar 74000000)) J / (q : ℝ) ^ (256 - #J)) ^ 7 ∧
      (SJ (th (dualVar 2380000)) J ^ 8 - 1) * (SJ (th (dualVar 74000000)) J / (q : ℝ) ^ (256 - #J)) ^ 7 ≤
        ((secondBound #J * firstBound #J ^ 7 : ℚ) : ℝ) := fun J => by
    have o1 := one_le_SJ (dualVar_pos (v := 74000000) (by norm_num)) J
    have p8 := sub_nonneg.2 (one_le_pow₀ (n := 8) (one_le_SJ (dualVar_pos (v := 2380000) (by norm_num)) J))
    have p7 : 0 ≤ SJ (th (dualVar 74000000)) J / (q : ℝ) ^ (256 - #J) := div_nonneg (by linarith) (pow_pos q_pos _).le
    refine ⟨mul_nonneg p8 (pow_nonneg p7 7), ?_⟩
    rw [Rat.cast_mul, Rat.cast_pow]
    exact mul_le_mul (second_le J) (pow_le_pow_left₀ p7 (first_le J) 7) (pow_nonneg p7 7) (p8.trans (second_le J))
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => (key J).1).trans ?_
  refine (sum_le_sum fun J _ => (key J).2).trans ?_
  rw [← powerset_univ, sum_powerset_apply_card (fun j => ((secondBound j * firstBound j ^ 7 : ℚ) : ℝ)), card_univ,
    Fintype.card_fin, Rat.cast_sum]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [← Nat.choose_eq_descFactorial_div_factorial, nsmul_eq_mul, Rat.cast_mul (_ : ℚ) (_ * _), Rat.cast_natCast]

open Rime.Lemmas in
theorem matrices : Matrices := by
  have split : (1 / 2 ^ 1800 : ℝ) = 1 / 2 ^ 300 * (1 / 2 ^ 1500) := by rw [div_mul_div_comm, one_mul, ← pow_add]
  have r1 : 0 < √(74000000 : ℝ) := by positivity
  have r2 : 0 < √(2380000 : ℝ) := by positivity
  have av := avg_epsM_le 8 7 (s1 := √74000000) r2
  rw [sq_sqrt (by norm_num), sq_sqrt (by norm_num)] at av
  have share : mean (unif (Fin 8 → Fin 7 → Rq)) (fun A => ind ¬ GoodAtRows A) ≤ .ofReal (1 / 2 ^ 300) := by
    refine markov_unif (α := Ring.Mat 8 7) (fun A => epsM (Ring.barA A) fun i => dualVar (Ring.blk 8 7 √74000000 √2380000 i ^ 2))
      (fun A => epsM_nonneg A (Ring.blk_pos r1 r2)) _ (b := 1 / 2 ^ 1500) (by positivity)
      (fun A hA V h1 h2 => le_trans (epsM_mono _ ?_ ?_) hA) ((av.trans avgB_le).trans_eq split)
    all_goals
      have a1 (p) : (74000000 : ℝ) ≤ choice.ζ * V (.inl p) := by have := h1 p; show _ ≤ 0.14 * _; linarith
      have a2 (p) : (2380000 : ℝ) ≤ choice.ζ * V (.inr p) := by have := h2 p; show _ ≤ 0.14 * _; linarith
      rintro (i | i)
    · exact dualVar_pos (lt_of_lt_of_le (by norm_num) (a1 i))
    · exact dualVar_pos (lt_of_lt_of_le (by norm_num) (a2 i))
    · rw [Ring.blk_inl, sq_sqrt (by norm_num)]; exact dualVar_anti (by norm_num) (a1 i)
    · rw [Ring.blk_inr, sq_sqrt (by norm_num)]; exact dualVar_anti (by norm_num) (a2 i)
  refine ⟨share, by_contra fun h => ?_⟩
  have all : (fun A => ind ¬ GoodAtRows A) = fun _ => 1 := funext fun A => ind_pos fun g => h ⟨A, g⟩
  rw [all, mean_const, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ (by positivity), one_mul] at share
  exact absurd share (not_le.2 (one_lt_pow₀ one_lt_two (by norm_num)))
end EarnedNearer.Witness
