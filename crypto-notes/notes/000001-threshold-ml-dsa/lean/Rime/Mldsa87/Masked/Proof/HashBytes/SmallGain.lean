import Rime.Mldsa87.Masked.Proof.Bound.SmallGain
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Mldsa87.MaskedForm.Joined
open Real Finset Shared.Games Common
open Rime.Mldsa87.MaskedForm.Bound (Within Low sqrt_le root_le)
structure Wider (v : Gains) (B : ℕ) : Prop where
  hideX : ∀ k ≤ 32, ∀ n μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 * √μ
  hideE : ∀ k ≤ 32, ∀ n ≤ B, ∀ μ, 0 ≤ μ → 0 ≤ v.hideE k n μ ∧ v.hideE k n μ ≤ 2 ^ 142 * μ
  search : ∀ k ≤ 32, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.search k n μ ≤ 2 ^ 157 * μ
  collide : ∀ k ≤ 32, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.collide k n μ ≤ 2 ^ 426 * μ
  fresh : ∀ k ≤ 32, ∀ n ≤ B, ∀ m μ, 0 ≤ μ → 0 ≤ v.freshX k n m μ ∧ v.freshX k n m μ ≤ √(2 ^ 142 * m * μ) ∧
    v.freshE k n m μ ≤ 2 ^ 142 * m * μ
  factor : ∀ k ≤ 32, ∀ n ≤ B, ∀ M, v.factor k n M ≤ 2 ^ 429 / M
theorem Wider.low {v : Gains} {B : ℕ} (h : Wider v B) (c : ℕ → ℕ) (hc : ∀ k ≤ 16, c k ≤ 32) : Low (v.under c 0) B :=
  ⟨fun k hk _ => h.hideX _ (hc k hk) _, fun k hk _ hn => h.hideE _ (hc k hk) _ hn, fun k hk _ hn => h.collide _ (hc k hk) _ hn,
    fun k hk _ hn => h.fresh _ (hc k hk) _ hn, fun k hk _ hn => h.factor _ (hc k hk) _ hn⟩
theorem wider_looks {q d h N : ℕ} (w : Within (2 * q) d (2 * h) N) : Wider (looks q d h) (3 * 2 ^ 140) := by
  obtain ⟨w1, w2, w3, w4, -⟩ := w
  have q₀ : q ≤ 2 ^ 119 := by omega
  have h₀ : h ≤ 2 ^ 89 := by omega
  have q' : (q : ℝ) ≤ 2 ^ 119 := by exact_mod_cast q₀
  have d' : (d : ℝ) ≤ 2 ^ 120 := by exact_mod_cast w1.trans w2
  have dq : (d : ℝ) * q ≤ 2 ^ 149 := by exact_mod_cast (show d * q ≤ 2 ^ 149 by nlinarith)
  have kh (k : ℕ) (hk : k ≤ 32) : (k : ℝ) * h ≤ 32 * 2 ^ 89 := by exact_mod_cast Nat.mul_le_mul hk h₀
  have kq (k : ℕ) (hk : k ≤ 32) : (k : ℝ) * q ≤ 32 * 2 ^ 119 := by exact_mod_cast Nat.mul_le_mul hk q₀
  have nn (n : ℕ) (hn : n ≤ 3 * 2 ^ 140) : (n : ℝ) ≤ 3 * 2 ^ 140 := by exact_mod_cast hn
  have lay (k : ℕ) (hk : k ≤ 32) {μ : ℝ} (hμ : 0 ≤ μ) : 2 * √(k * d * q * μ) ≤ 2 ^ 78 * √μ := by
    have : (k : ℝ) ≤ 32 := by exact_mod_cast hk
    have e : (k : ℝ) * d * q * μ ≤ (2 ^ 77 * √μ) ^ 2 := by
      rw [mul_pow, sq_sqrt hμ, mul_assoc (k : ℝ)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul this dq (by positivity) (by norm_num)).trans (by norm_num)) hμ
    exact (mul_le_mul_of_nonneg_left (sqrt_le (mul_nonneg (by norm_num) (sqrt_nonneg _)) e) zero_le_two).trans (le_of_eq (by ring))
  have own (k : ℕ) (hk : k ≤ 32) (n : ℕ) (hn : n ≤ 3 * 2 ^ 140) {μ : ℝ} (hμ : 0 ≤ μ) : ((n : ℝ) + k * h) * μ ≤ 2 ^ 142 * μ :=
    mul_le_mul_of_nonneg_right (by linarith [kh k hk, nn n hn]) hμ
  refine ⟨fun k hk n μ hμ => ⟨by simp only [looks, Gains.quantum]; positivity, lay k hk hμ⟩,
    fun k hk n hn μ hμ => ⟨by simp only [looks, Gains.quantum]; positivity, own k hk n hn hμ⟩, fun k hk n hn μ hμ => ?_,
    fun k hk n hn μ hμ => (min_le_left _ _).trans ?_, fun k hk n hn m μ hμ => ?_, fun k hk n hn M => (min_le_left _ _).trans ?_⟩
  · have a : ((n : ℝ) + k * h) * μ ≤ (2 ^ 71 * √μ) ^ 2 := by
      rw [mul_pow, sq_sqrt hμ]; exact (own k hk n hn hμ).trans (mul_le_mul_of_nonneg_right (by norm_num) hμ)
    refine (root_le (A := 2 ^ 71 * √μ) (mul_nonneg (by norm_num) (sqrt_nonneg _)) a
      (mul_nonneg zero_le_two (sqrt_nonneg _)) (lay k hk hμ)).trans ?_
    rw [← add_mul, mul_pow, sq_sqrt hμ]; exact mul_le_mul_of_nonneg_right (by norm_num) hμ
  · have k' : (k : ℝ) ≤ 32 := by exact_mod_cast hk
    have i : max (2 * (k : ℝ) - 1) 0 ≤ 63 := max_le (by linarith) (by norm_num)
    have i0 : 0 ≤ max (2 * (k : ℝ) - 1) 0 := le_max_right _ _
    have c : max (2 * (k : ℝ) - 1) 0 * q + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * q ≤ 63 * 2 ^ 119 := by gcongr
      linarith [kh k hk]
    have δ : max (2 * (k : ℝ) - 1) 0 * d + k * h ≤ 2 ^ 126 := by
      have : max (2 * (k : ℝ) - 1) 0 * d ≤ 63 * 2 ^ 120 := by gcongr
      linarith [kh k hk]
    have r : √(2 * (max (2 * (k : ℝ) - 1) 0 * d + k * h) * (max (2 * (k : ℝ) - 1) 0 * q + k * h)) ≤ 2 ^ 126 :=
      sqrt_le (by positivity) ((show _ ≤ (2 : ℝ) * 2 ^ 126 * 2 ^ 125 by gcongr).trans (by norm_num))
    simp only [Gains.quantum]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((show _ ≤ ((2 : ℝ) ^ 142) ^ 2 * 2 ^ 142 from mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith [nn n hn]) 2) (by linarith [nn n hn]) (by positivity) (by positivity)).trans (by norm_num)) hμ
  · have s : ((k : ℝ) * q + (n + k * h)) * m * μ ≤ 2 ^ 142 * m * μ := by
      have : (k : ℝ) * q + (n + k * h) ≤ 2 ^ 142 := by linarith [kh k hk, kq k hk, nn n hn]
      gcongr
    exact ⟨sqrt_nonneg _, sqrt_le_sqrt s, s⟩
  · have s : 2 * (k : ℝ) * q + (n + k * h) ≤ 2 ^ 142 := by linarith [kh k hk, kq k hk, nn n hn]
    have p : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    simp only [Gains.quantum]
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : π ^ 2 * (2 * (k : ℝ) * q + (n + k * h)) ^ 3 ≤ 4 ^ 2 * (2 ^ 142) ^ 3 := by gcongr
    linarith [show (4 : ℝ) ^ 2 * (2 ^ 142) ^ 3 / 3 ≤ 2 ^ 429 by norm_num]
end Rime.Mldsa87.MaskedForm.Joined
