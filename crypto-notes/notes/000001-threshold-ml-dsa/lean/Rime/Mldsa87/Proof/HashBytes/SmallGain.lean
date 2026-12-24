import Rime.Mldsa87.Proof.Bound.SmallGain
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.Joined
open Real Shared.Games Common
open Rime.Bound (sqrt_le root_le)
open Rime.Mldsa87.Bound (Inside Low LowM)
variable {q d h N : ℕ} (w : Inside (2 * q) d (2 * h) N)
include w
theorem inside {k n : ℕ} (hk : k ≤ 32) (hn : n ≤ 2 ^ 140) : (k : ℝ) ≤ 32 ∧ (q : ℝ) ≤ 2 ^ 119 ∧ (d : ℝ) ≤ 2 ^ 120 ∧
    (d : ℝ) * q ≤ 2 ^ 149 ∧ (k : ℝ) * h ≤ 16 * 2 ^ 90 ∧ (k : ℝ) * q ≤ 16 * 2 ^ 120 ∧ (n : ℝ) ≤ 2 ^ 140 ∧ (h : ℝ) ≤ 2 ^ 89 := by
  obtain ⟨w1, w2, w3, w4, -⟩ := w
  have q' : q ≤ 2 ^ 119 := by omega
  have h' : h ≤ 2 ^ 89 := by omega
  have dq : d * q ≤ 2 ^ 149 := by nlinarith
  exact ⟨by exact_mod_cast hk, by exact_mod_cast q', by exact_mod_cast w1.trans w2, by exact_mod_cast dq,
    by exact_mod_cast (Nat.mul_le_mul hk h').trans (by norm_num), by exact_mod_cast (Nat.mul_le_mul hk q').trans (by norm_num),
    by exact_mod_cast hn, by exact_mod_cast h'⟩
theorem layers_le {k : ℕ} (hk : k ≤ 32) {μ : ℝ} (hμ : 0 ≤ μ) : 2 * √(k * d * q * μ) ≤ 2 ^ 78 * √μ := by
  obtain ⟨k', -, -, dq, -⟩ := inside w hk (Nat.zero_le _)
  have e : (k : ℝ) * d * q * μ ≤ (2 ^ 77 * √μ) ^ 2 := by
    rw [mul_pow, sq_sqrt hμ, mul_assoc (k : ℝ)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul k' dq (by positivity) (by norm_num)).trans (by norm_num)) hμ
  exact (mul_le_mul_of_nonneg_left (sqrt_le (mul_nonneg (by norm_num) (sqrt_nonneg _)) e) zero_le_two).trans (le_of_eq (by ring))
theorem own_mul {k n : ℕ} (hk : k ≤ 32) (hn : n ≤ 2 ^ 140) {μ : ℝ} (hμ : 0 ≤ μ) : ((n : ℝ) + k * h) * μ ≤ 2 ^ 141 * μ := by
  obtain ⟨-, -, -, -, kh, -, n', -⟩ := inside w hk hn
  exact mul_le_mul_of_nonneg_right (by linarith) hμ
theorem low_looks : Low (looks q d h) 32 (2 ^ 140) := by
  refine ⟨fun k hk n μ hμ => ⟨by simp only [looks, Gains.quantum]; positivity, layers_le w hk hμ⟩, fun k hk n hn μ hμ => own_mul w hk hn hμ,
    fun k hk n hn μ hμ => ?_, fun k hk n hn μ hμ => (min_le_left _ _).trans ?_, fun k hk n hn m μ hμ => ?_,
    fun k hk n hn M => (min_le_left _ _).trans ?_,
    fun _ _ _ _ _ => by simp only [looks, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity⟩
  · have a : ((n : ℝ) + k * h) * μ ≤ (2 ^ 71 * √μ) ^ 2 := by
      rw [mul_pow, sq_sqrt hμ]; exact (own_mul w hk hn hμ).trans (mul_le_mul_of_nonneg_right (by norm_num) hμ)
    refine (root_le (by positivity) a (by positivity) (layers_le w hk hμ)).trans ?_
    rw [← add_mul, mul_pow, sq_sqrt hμ]; exact mul_le_mul_of_nonneg_right (by norm_num) hμ
  · obtain ⟨k', q', d', -, kh, -, n', -⟩ := inside w hk hn
    have i : max (2 * (k : ℝ) - 1) 0 ≤ 63 := max_le (by linarith) (by norm_num)
    have i0 : 0 ≤ max (2 * (k : ℝ) - 1) 0 := le_max_right _ _
    have c : max (2 * (k : ℝ) - 1) 0 * q + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * q ≤ 63 * 2 ^ 119 := by gcongr
      linarith
    have δ : max (2 * (k : ℝ) - 1) 0 * d + k * h ≤ 2 ^ 126 := by
      have : max (2 * (k : ℝ) - 1) 0 * d ≤ 63 * 2 ^ 120 := by gcongr
      linarith
    have r : √(2 * (max (2 * (k : ℝ) - 1) 0 * d + k * h) * (max (2 * (k : ℝ) - 1) 0 * q + k * h)) ≤ 2 ^ 126 :=
      sqrt_le (by positivity) ((show _ ≤ (2 : ℝ) * 2 ^ 126 * 2 ^ 125 by gcongr).trans (by norm_num))
    simp only [Gains.quantum]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((show _ ≤ ((2 : ℝ) ^ 141) ^ 2 * 2 ^ 141 from mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith) 2) (by linarith) (by positivity) (by positivity)).trans (by norm_num)) hμ
  · obtain ⟨-, -, -, -, kh, kq, n', -⟩ := inside w hk hn
    have s : ((k : ℝ) * q + (n + k * h)) * m * μ ≤ 2 ^ 141 * m * μ := by
      have : (k : ℝ) * q + (n + k * h) ≤ 2 ^ 141 := by linarith
      gcongr
    exact ⟨sqrt_nonneg _, sqrt_le_sqrt s, s⟩
  · obtain ⟨-, -, -, -, kh, kq, n', -⟩ := inside w hk hn
    have s : 2 * (k : ℝ) * q + (n + k * h) ≤ 2 ^ 141 := by linarith
    have p : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    simp only [Gains.quantum]
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : π ^ 2 * (2 * (k : ℝ) * q + (n + k * h)) ^ 3 ≤ 4 ^ 2 * (2 ^ 141) ^ 3 := by gcongr
    linarith [show (4 : ℝ) ^ 2 * (2 ^ 141) ^ 3 / 3 ≤ 2 ^ 426 by norm_num]
theorem lowM_looks : LowM (.looks q d h) 32 (2 ^ 140) := by
  refine ⟨fun k hk n hn => ⟨le_min (by simp only [More.quantum]; positivity) (by positivity), (min_le_right _ _).trans ?_, le_rfl⟩,
    fun k hk n μ hμ => layers_le w hk hμ, fun k hk n hn μ hμ => own_mul w hk hn hμ, fun k hk n hn => ?_,
    fun _ _ _ _ => by simp only [More.looks, More.quantum]; constructor <;> positivity⟩
  · obtain ⟨k', -, -, dq, kh, kq, n', -⟩ := inside w hk hn
    have N' : (n : ℝ) + k * h ≤ 2 ^ 141 := by linarith
    have a : √((2 * k * q + ((n : ℝ) + k * h)) * d * q) ≤ 2 ^ 146 := sqrt_le (by norm_num) (by
      rw [mul_assoc]; exact (mul_le_mul (show _ ≤ (2 : ℝ) ^ 142 by linarith) dq (by positivity) (by norm_num)).trans (by norm_num))
    have b : √(2 * k * q * ((n : ℝ) + k * h)) ≤ 2 ^ 133 := sqrt_le (by norm_num)
      ((mul_le_mul (show _ ≤ (2 : ℝ) ^ 125 by linarith) N' (by positivity) (by norm_num)).trans (by norm_num))
    have e := mul_le_mul (mul_le_mul_of_nonneg_left k' (show (0 : ℝ) ≤ 74 by norm_num)) a (sqrt_nonneg _) (by norm_num)
    have r : √((2 ^ 440 : ℕ) : ℝ) = 2 ^ 220 := by rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
    rw [r, div_le_iff₀ (by positivity)]
    norm_num at e b N' ⊢; linarith
  · obtain ⟨-, -, -, dq, -, -, n', h'⟩ := inside w hk hn
    have a : √((d : ℝ) * q) ≤ 2 ^ 75 := sqrt_le (by norm_num) (dq.trans (by norm_num))
    have b : √((n : ℝ) + h) ≤ 2 ^ 71 := sqrt_le (by norm_num) (by linarith [show (2 : ℝ) ^ 140 + 2 ^ 90 ≤ (2 ^ 71) ^ 2 by norm_num])
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [show (2 : ℝ) ^ 75 + 2 ^ 71 / 2 ≤ 2 ^ 76 by norm_num]) 2)
      (by norm_num)
end Rime.Mldsa87.Joined
