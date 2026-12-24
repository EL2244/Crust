import Rime.Estimates.Proof.Bound.NumSmall
import Rime.Estimates.Proof.Statement.Small
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Bound
open Real Shared.Games Shared.GamesRime Common
open Rime.Estimates.Num (sqrt_le root_le)
structure Low (v : Gains) (B : ℕ) (E : ℝ) : Prop where
  hideX : ∀ k ≤ 8, ∀ n μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ v.hideX k n μ ≤ 2 ^ 78 * √μ
  hideE : ∀ k ≤ 8, ∀ n ≤ B, ∀ μ, 0 ≤ μ → 0 ≤ v.hideE k n μ ∧ v.hideE k n μ ≤ E * μ
  collide : ∀ k ≤ 8, ∀ n ≤ B, ∀ μ, 0 ≤ μ → v.collide k n μ ≤ E ^ 3 * μ
  fresh : ∀ k ≤ 8, ∀ n ≤ B, ∀ m μ, 0 ≤ μ → 0 ≤ v.freshX k n m μ ∧ v.freshX k n m μ ≤ √(E * m * μ) ∧ v.freshE k n m μ ≤ E * m * μ
  factor : ∀ k ≤ 8, ∀ n ≤ B, ∀ M, v.factor k n M ≤ 6 * E ^ 3 / M
theorem Low.under {v : Gains} {B B' n₀ : ℕ} {E : ℝ} {c : ℕ → ℕ} (h : Low v B E) (hc : ∀ k ≤ 8, c k ≤ 8) (hB : B' + 8 * n₀ ≤ B) :
    Low (v.under c n₀) B' E :=
  have l : ∀ k ≤ 8, ∀ n ≤ B', n + k * n₀ ≤ B := fun k hk n hn => by have := Nat.mul_le_mul_right n₀ hk; omega
  ⟨fun k hk n => h.hideX _ (hc k hk) _, fun k hk n hn => h.hideE _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.collide _ (hc k hk) _ (l k hk n hn), fun k hk n hn => h.fresh _ (hc k hk) _ (l k hk n hn),
    fun k hk n hn => h.factor _ (hc k hk) _ (l k hk n hn)⟩
theorem Low.mild {v : Gains} {B : ℕ} (h : Low v B (2 ^ 141)) : Num.Mild v B := ⟨h.hideX, h.hideE, h.fresh⟩
theorem low_quantum {q d h N B : ℕ} {E : ℝ} (w : Within q d h N) (hE : B + 2 ^ 128 ≤ E) : Low (Gains.quantum q d h) B E := by
  obtain ⟨w1, w2, w3, w4, -⟩ := w
  have q' : (q : ℝ) ≤ 2 ^ 120 := by exact_mod_cast w2
  have d' : (d : ℝ) ≤ 2 ^ 120 := by exact_mod_cast w1.trans w2
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w3
  have h' : (h : ℝ) ≤ 2 ^ 90 := by exact_mod_cast w4
  have kh (k : ℕ) (hk : k ≤ 8) : (k : ℝ) * h ≤ 8 * 2 ^ 90 :=
    mul_le_mul (by exact_mod_cast hk) h' (Nat.cast_nonneg _) (by norm_num)
  have kq (k : ℕ) (hk : k ≤ 8) : (k : ℝ) * q ≤ 8 * 2 ^ 120 :=
    mul_le_mul (by exact_mod_cast hk) q' (Nat.cast_nonneg _) (by norm_num)
  have nn (n : ℕ) (hn : n ≤ B) : (n : ℝ) ≤ B := by exact_mod_cast hn
  have E0 : 0 ≤ E := le_trans (by positivity) hE
  refine ⟨fun k hk n μ hμ => ⟨by simp only [Gains.quantum]; positivity, ?_⟩, fun k hk n hn μ hμ => ⟨by simp only [Gains.quantum]; positivity, ?_⟩,
    fun k hk n hn μ hμ => ?_, fun k hk n hn m μ hμ => ?_, fun k hk n hn M => ?_⟩
  · have : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    have e : (k : ℝ) * d * q * μ ≤ (2 ^ 77 * √μ) ^ 2 := by
      rw [mul_pow, sq_sqrt hμ, mul_assoc (k : ℝ)]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul this dq (by positivity) (by norm_num)).trans (by norm_num)) hμ
    exact (mul_le_mul_of_nonneg_left (sqrt_le (mul_nonneg (by norm_num) (sqrt_nonneg _)) e) zero_le_two).trans (le_of_eq (by ring))
  · exact mul_le_mul_of_nonneg_right (by linarith [kh k hk, nn n hn]) hμ
  · have k' : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    have i : max (2 * (k : ℝ) - 1) 0 ≤ 16 := max_le (by linarith) (by norm_num)
    have i0 : 0 ≤ max (2 * (k : ℝ) - 1) 0 := le_max_right _ _
    have c : max (2 * (k : ℝ) - 1) 0 * q + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * q ≤ 16 * 2 ^ 120 := by gcongr
      linarith [kh k hk]
    have δ : max (2 * (k : ℝ) - 1) 0 * d + k * h ≤ 2 ^ 125 := by
      have : max (2 * (k : ℝ) - 1) 0 * d ≤ 16 * 2 ^ 120 := by gcongr
      linarith [kh k hk]
    have r : √(2 * (max (2 * (k : ℝ) - 1) 0 * d + k * h) * (max (2 * (k : ℝ) - 1) 0 * q + k * h)) ≤ 2 ^ 126 :=
      sqrt_le (by positivity) ((show _ ≤ (2 : ℝ) * 2 ^ 125 * 2 ^ 125 by gcongr).trans (by norm_num))
    simp only [Gains.quantum]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((show _ ≤ E ^ 2 * E from mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith [nn n hn]) 2) (by linarith [nn n hn]) (by positivity) (by positivity)).trans (le_of_eq (by ring))) hμ
  · have s : ((k : ℝ) * q + (n + k * h)) * m * μ ≤ E * m * μ := by
      have : (k : ℝ) * q + (n + k * h) ≤ E := by linarith [kh k hk, kq k hk, nn n hn]
      gcongr
    exact ⟨sqrt_nonneg _, sqrt_le_sqrt s, s⟩
  · have s : 2 * (k : ℝ) * q + (n + k * h) ≤ E := by linarith [kh k hk, kq k hk, nn n hn]
    have p : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    simp only [Gains.quantum]
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : π ^ 2 * (2 * (k : ℝ) * q + (n + k * h)) ^ 3 ≤ 4 ^ 2 * E ^ 3 := by gcongr
    linarith [pow_nonneg E0 3]
theorem search_le {q d h N n : ℕ} (w : Within q d h N) (hn : n ≤ 2 ^ 140) : (Gains.quantum q d h).search 1 n (1 / 2 ^ 384) ≤ 1 / 2 ^ 200 := by
  obtain ⟨-, -, w3, w4, -⟩ := w
  have dq : (d : ℝ) * q ≤ 2 ^ 150 := by exact_mod_cast w3
  have h' : (h : ℝ) ≤ 2 ^ 90 := by exact_mod_cast w4
  have n' : (n : ℝ) ≤ 2 ^ 140 := by exact_mod_cast hn
  have b : √(((1 : ℕ) : ℝ) * d * q * (1 / 2 ^ 384)) ≤ 1 / 2 ^ 110 := sqrt_le (by norm_num) (by
    rw [Nat.cast_one, one_mul]; exact (mul_le_mul_of_nonneg_right dq (by norm_num)).trans (by norm_num))
  refine (root_le (A := 1 / 2 ^ 110) (X := 2 * (1 / 2 ^ 110)) (by norm_num) ?_ (by positivity) (by linarith)).trans (by norm_num)
  rw [Nat.cast_one, one_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add n' h') (by norm_num)).trans (by norm_num)
end Rime.Estimates.Bound
