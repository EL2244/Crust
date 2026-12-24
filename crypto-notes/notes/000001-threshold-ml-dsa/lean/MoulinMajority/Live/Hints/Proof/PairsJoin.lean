import MoulinMajority.Live.Hints.Proof.PairsPlan
import Common.Smoothing.Proof.Image
/-! # Two low offsets: from the steps to the share of matrices -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Classical Shared.Games
open scoped ENNReal BigOperators
set_option exponentiation.threshold 200000
set_option linter.constructorNameAsVariable false

/-- The pairs (n, n') with n' < n. -/
def below (N : ℕ) : Finset (Fin N × Fin N) := {x | x.2 < x.1}
theorem sum_below {N : ℕ} {M : Type} [AddCommMonoid M] (f : Fin N → Fin N → M) :
    ∑ n, ∑ n' with n' < n, f n n' = ∑ x ∈ below N, f x.1 x.2 := by
  rw [below, sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun n _ => sum_filter ..
theorem ne_of_below {N : ℕ} {x : Fin N × Fin N} (h : x ∈ below N) : x.1 ≠ x.2 := (mem_filter.1 h).2.ne'
theorem card_below (N : ℕ) : #(below N) * 2 = N * (N - 1) := by
  have := sum_below (N := N) (M := ℕ) fun _ _ => 1
  rw [← card_eq_sum_ones] at this
  rw [← this, ← sum_range_id_mul_two, ← Fin.sum_univ_eq_sum_range (fun i => i)]
  refine congrArg (· * 2) (sum_congr rfl fun n _ => ?_)
  rw [← card_eq_sum_ones, ← Fin.card_Iio]
  exact congrArg _ (by ext; simp)
attribute [irreducible] below
theorem dn_le {r : Fin (6 * 256) → ZMod 1024} {m : ℕ} (h : total r ≤ 16 * m) : ∑ i, dn (r i) ≤ m := by
  have : 16 * ∑ i, dn (r i) ≤ total r := by
    rw [mul_sum]; exact sum_le_sum fun i _ => Nat.mul_div_le _ _
  omega

theorem pairs_of (one : OnePair) (mom : Moment) {μ c K w z : ℝ} {m C : ℕ} (cor : Correlation μ) (flat : Flatness c) (hm : m ≤ 78600)
    (μ0 : 0 < μ) (c0 : 0 ≤ c) (w0 : 0 ≤ w) (hC : #(below 8192) = C) (C0 : 0 < C)
    (hK : ratio⁻¹ ^ (2 * m) * (c / (1 - ratio ^ 2) + 0.69⁻¹ ^ 640 * (1 - 0.51 * (1 - 0.69)) ^ 1536) ≤ K)
    (hw : (C : ℝ) ^ 19 * (2 ^ 21 * C * μ ^ 1536) ≤ w ^ 20) (hz : K * w ≤ z) : Pairs (16 * m) z := by
  obtain ⟨H, up, low, m1, m2⟩ := cor
  have r0 : 0 < ratio := by norm_num [ratio]
  have r1 : ratio < 1 := by norm_num [ratio]
  have q0 : (0 : ℝ) < q := by norm_num [q]
  have H0 (D) : 0 ≤ H D := le_trans (div_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (sum_nonneg fun r _ => mul_nonneg (pow_nonneg r0.le _) (pow_nonneg r0.le _))) zero_le_one) q0.le) (up D)
  let Y (A : Mat) (x : Fin 8192 × Fin 8192) : ℝ := ∏ i, H (step A x.2 i - step A x.1 i)
  have Y0 (A x) : 0 ≤ Y A x := prod_nonneg fun _ _ => H0 _
  have K0 : 0 ≤ K := le_trans (by
    have : 0 < 1 - ratio ^ 2 := by norm_num [ratio]
    positivity) hK
  rw [Pairs, ← Smoothing.ofReal_half_pow]
  refine Smoothing.markov_unif (fun A => ∑ x ∈ below 8192, Y A x ^ 20) (fun A => sum_nonneg fun x _ => pow_nonneg (Y0 A x) _) _
    (b := 2 ^ 21 * C * μ ^ 1536) (by positivity) (fun A hA a => ?_) ?_
  · have hZ : ∑ x ∈ below 8192, Y A x ≤ w := by
      refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) w0 ?_
      refine (pow_sum_le_card_mul_sum_pow (fun x _ => Y0 A x) 19).trans (le_trans ?_ hw)
      rw [hC]
      exact mul_le_mul_of_nonneg_left hA (by positivity)
    rw [sum_below]
    calc _ ≤ ∑ x ∈ below 8192, ENNReal.ofReal (K * Y A x) := sum_le_sum fun x _ => by
          refine le_trans ?_ ((one ratio 0.51 c 0.69 640 m H r0 r1 (by norm_num) (by norm_num) (by norm_num) c0 up low
            (fun j hj => flat j (hj.trans hm)) a (step A x.1) (step A x.2)).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (Y0 A x))))
          exact sum_le_sum fun r _ => mul_le_mul_right (ind_mono fun h => ⟨dn_le h.1, dn_le h.2⟩) _
      _ = .ofReal (K * ∑ x ∈ below 8192, Y A x) := by
          rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg K0 (Y0 A x)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hZ K0).trans hz)
  · have each (x) (hx : x ∈ below 8192) : (∑ A, Y A x ^ 20) / (Fintype.card Mat : ℝ) ≤ μ ^ 1536 := by
      have := mom H 20 μ H0 μ0.le m1 m2 x.1 x.2 (ne_of_below (N := 8192) hx)
      rwa [expect_eq_sum_div_card, card_univ] at this
    rw [sum_comm (s := univ) (t := below 8192), sum_div]
    refine (sum_le_card_nsmul (below 8192) _ (μ ^ 1536) each).trans (le_of_eq ?_)
    · rw [hC, nsmul_eq_mul]
      generalize μ ^ 1536 = y
      ring

theorem ratio_power : ratio⁻¹ ^ (2 * 78600) ≤ 389 * 10 ^ 48 := by
  have h : 1350 ^ 157200 ≤ 389 * 10 ^ 48 * 1349 ^ 157200 := by decide +kernel
  have h' : ((1350 ^ 157200 : ℕ) : ℝ) ≤ (389 * 10 ^ 48 * 1349 ^ 157200 : ℕ) := Nat.cast_le.2 h
  rw [ratio, inv_div, div_pow, div_le_iff₀ (pow_pos (by norm_num) _), show 2 * 78600 = 157200 from rfl]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at h'
  exact h'
theorem small_part : (0.69 : ℝ)⁻¹ ^ 640 * (1 - 0.51 * (1 - 0.69)) ^ 1536 ≤ 1 / 10 ^ 9 := by
  have h : ((100 / 69 : ℚ)) ^ 640 * (8419 / 10000) ^ 1536 ≤ 1 / 10 ^ 9 := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).2 h
  rw [show (0.69 : ℝ)⁻¹ = ((100 / 69 : ℚ) : ℝ) by norm_num, show (1 - 0.51 * (1 - 0.69) : ℝ) = ((8419 / 10000 : ℚ) : ℝ) by norm_num]
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow] at h'
  exact h'.trans_eq (by norm_num)
theorem moment_part : ((33550336 : ℕ) : ℝ) ^ 19 * (2 ^ 21 * (33550336 : ℕ) * 0.15972 ^ 1536) ≤ (457 / 10 ^ 56) ^ 20 := by
  have h : ((33550336 : ℕ) : ℚ) ^ 19 * (2 ^ 21 * (33550336 : ℕ) * (15972 / 100000) ^ 1536) ≤ (457 / 10 ^ 56) ^ 20 := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).2 h
  rw [show (0.15972 : ℝ) = ((15972 / 100000 : ℚ) : ℝ) by norm_num, show (457 / 10 ^ 56 : ℝ) = ((457 / 10 ^ 56 : ℚ) : ℝ) by norm_num]
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at h'
  exact h'
theorem pairs_from (one : OnePair) (mom : Moment) (cor : Correlation 0.15972) (flat : Flatness 0.000103) : Pairs 1257600 0.00013 := by
  have hC : #(below 8192) = 33550336 := by have := card_below 8192; omega
  refine pairs_of one mom (m := 78600) (K := 389 * 10 ^ 48 * 0.06956) (w := 457 / 10 ^ 56) cor flat le_rfl (by norm_num) (by norm_num)
    (by norm_num) hC (by norm_num) ?_ moment_part (by norm_num)
  refine mul_le_mul ratio_power ((add_le_add le_rfl small_part).trans (by norm_num [ratio])) ?_ (by norm_num)
  have : 0 < 1 - ratio ^ 2 := by norm_num [ratio]
  positivity
end MoulinMajority.Live.Hints
