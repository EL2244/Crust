import LookupBox.PackingVerdict
/-! Groups of blocks, and beta at the caps with the proved ranges. -/
open Finset
namespace LookupBox.BuildRelation
/-- blocks that follow b in its group, K blocks read, k a mask -/
def follow (K k b : ℕ) : ℕ := min (b / k * k + k - 1) (K - 1) - b
/-- In one pass at most K/k + 1 blocks have u = j, so G = K/k + V serves V passes. -/
theorem groups (K k j : ℕ) (hk : 0 < k) : (#{b ∈ range K | follow K k b = j} : ℝ) ≤ K / k + 1 := by
  have : #{b ∈ range K | follow K k b = j} ≤ #(range (K / k + 1)) := card_le_card_of_injOn (· / k)
    (fun b h => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 h).1).le))) fun b h c h' e => by
      obtain ⟨h1, h2⟩ := mem_filter.1 h; obtain ⟨h3, h4⟩ := mem_filter.1 h'
      have := mem_range.1 h1; have := mem_range.1 h3
      have := Nat.lt_div_mul_add (a := b) hk; have := Nat.lt_div_mul_add (a := c) hk
      dsimp only at e
      rw [follow, e] at h2; rw [follow] at h4; rw [e] at *; omega
  rw [card_range] at this
  exact (Nat.cast_le.2 this).trans (by push_cast; exact add_le_add_left Nat.cast_div_le _)
theorem beta_le {K G sK sG B : ℝ} (h0 : 0 ≤ K) (h1 : √K ≤ sK) (h2 : √(K * (2 ^ 19 * 1.012) ^ 2 + G * (2 ^ 22 * 1.127) ^ 2) ≤ sG)
    (h : 2 ^ 52 + K * 5 * (2 ^ 8) ^ 2 * 2048 ^ 3 / 4 + 8 * K * (652.5 * (2 ^ 17 * 1.012)) ^ 2
      + (sK * 8448 * (2048 * 45.26) / 2 + 2 * 652.5 * (2 ^ 19 * 1.012) * sK + 652.5 * sG) ^ 2 ≤ B) :
    beta2 2048 5 K K G (2 ^ 8) 8448 (2 ^ 17 * 1.012) (2 ^ 19 * 1.012) (2 ^ 22 * 1.127) (2 ^ 52) ≤ B := by
  have a : 2048 / Real.pi + 1 / 2 ≤ 652.5 := by
    have : 2048 / Real.pi ≤ 652 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_d4])
    linarith
  have s2 : √2048 ≤ 45.26 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have := (Real.sqrt_nonneg K).trans h1
  refine le_trans ?_ h
  unfold beta2; dsimp only; gcongr
/-- (K, k) = (384, 4), (512, 8) and (2048, 8), 16 passes, tables of <= 2^38 entries: beta <= 5.5e10 (2^35.68), 5.4e10 (2^35.66), 1.03e11 (2^36.59). -/
theorem beta_caps : beta2 2048 5 384 384 (384 / 4 + 16) (2 ^ 8) 8448 (2 ^ 17 * 1.012) (2 ^ 19 * 1.012) (2 ^ 22 * 1.127) (2 ^ 52) ≤ 5.5e10 ^ 2 ∧
    beta2 2048 5 512 512 (512 / 8 + 16) (2 ^ 8) 8448 (2 ^ 17 * 1.012) (2 ^ 19 * 1.012) (2 ^ 22 * 1.127) (2 ^ 52) ≤ 5.4e10 ^ 2 ∧
    beta2 2048 5 2048 2048 (2048 / 8 + 16) (2 ^ 8) 8448 (2 ^ 17 * 1.012) (2 ^ 19 * 1.012) (2 ^ 22 * 1.127) (2 ^ 52) ≤ 1.03e11 ^ 2 :=
  ⟨beta_le (sK := 19.6) (sG := 5.11e7) (by norm_num) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (by norm_num),
   beta_le (sK := 22.63) (sG := 4.4e7) (by norm_num) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (by norm_num),
   beta_le (sK := 45.26) (sG := 8.16e7) (by norm_num) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (by norm_num)⟩
end LookupBox.BuildRelation