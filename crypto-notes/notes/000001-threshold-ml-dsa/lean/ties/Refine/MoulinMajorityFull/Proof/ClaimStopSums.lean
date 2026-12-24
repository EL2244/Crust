import Refine.MoulinMajorityFull.Proof.ClaimTransfer
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Model.Bytes.MixedQueries
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

theorem tiny (a : ℕ) (h : 264 ≤ a) : (1 : ℝ) / 2 ^ a ≤ 1 / 2 ^ 256 / 2 ^ 8 := by
  rw [div_div, ← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
theorem two_255 : (2 : ℝ) / 2 ^ 255 = 4 * (1 / 2 ^ 256) := by norm_num

theorem calls_le96 (k : Kit G) (M : ℕ) (hc : Caps k (sent M)) (hr : Reach k M) : (calls (sent M) : ℝ) ≤ 2 ^ 96 := by
  have h1 : 32 * sent M ≤ G.maxAttempts := hr.2.2.1
  have h2 : G.maxAttempts ≤ 2 ^ 60 := hc.2.2.1
  have : calls (sent M) ≤ 2 ^ 96 := by unfold calls; norm_num at h2 ⊢; omega
  exact_mod_cast this
theorem clashes_le (k : Kit G) {M' : ℕ} (hc : Caps k M') (hk : keyClash k ≤ 1 / 2 ^ 200) : clashes k ≤ 1 / 2 ^ 160 := by
  unfold clashes
  have hH : (univ.filter fun h : Party G => k.host h = h).card ≤ 2 ^ 20 := hc.2.2.2.2.2.2.1
  have hcard : (univ.filter fun p : Party G × Party G => k.host p.1 = p.1 ∧ k.host p.2 = p.2 ∧ p.1 ≠ p.2).card ≤ 2 ^ 40 := by
    calc _ ≤ ((univ.filter fun h : Party G => k.host h = h) ×ˢ (univ.filter fun h : Party G => k.host h = h)).card := by
          refine card_le_card fun p hp => ?_
          simp only [mem_filter, mem_univ, true_and, mem_product] at hp ⊢
          exact ⟨hp.1, hp.2.1⟩
      _ = _ := card_product _ _
      _ ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul hH hH
      _ = 2 ^ 40 := by norm_num
  calc ((univ.filter fun p : Party G × Party G => k.host p.1 = p.1 ∧ k.host p.2 = p.2 ∧ p.1 ≠ p.2).card : ℝ) * keyClash k
      ≤ 2 ^ 40 * (1 / 2 ^ 200) := mul_le_mul (by exact_mod_cast hcard) hk (keyClash_nonneg k) (by positivity)
    _ = 1 / 2 ^ 160 := by norm_num
theorem qsearch_le (q d h n : ℕ) (μ μ' s1 s2 : ℝ) (_h0 : 0 ≤ μ) (hμ : μ ≤ μ') (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (ha : ((n : ℝ) + 2 * h) * μ' ≤ s1 ^ 2) (hb : 2 * (d : ℝ) * q * μ' ≤ s2 ^ 2) :
    (Mix.mixed q d h).search 2 n μ ≤ (s1 + 2 * s2) ^ 2 := by
  simp only [Mix.mixed, Common.Gains.quantum]
  push_cast
  have hx : √(((n : ℝ) + 2 * h) * μ) ≤ s1 :=
    (Real.sqrt_le_left hs1).2 ((mul_le_mul_of_nonneg_left hμ (by positivity)).trans ha)
  have hy : √(2 * (d : ℝ) * q * μ) ≤ s2 :=
    (Real.sqrt_le_left hs2).2 ((mul_le_mul_of_nonneg_left hμ (by positivity)).trans hb)
  exact pow_le_pow_left₀ (by positivity) (add_le_add hx (mul_le_mul_of_nonneg_left hy (by norm_num))) 2
theorem qcollide_le (q d h n : ℕ) (μ t1 t2 C : ℝ) (h0 : 0 ≤ μ) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2)
    (h1 : 2 * (3 * (d : ℝ)) * (3 * q) ≤ t1 ^ 2) (h2 : 6 * ((n : ℝ) + 2 * h) ≤ t2 ^ 2)
    (h3 : (3 * (q : ℝ) + (n + 2 * h)) * μ ≤ C) : (Mix.mixed q d h).collide 2 n μ ≤ (8 * t1 + t2) ^ 2 * C := by
  simp only [Mix.mixed, Mix.price]
  have i3 : max (2 * (2 : ℝ) - 1) 0 = 3 := by norm_num
  push_cast
  rw [i3]
  have hx : √(2 * (3 * (d : ℝ)) * (3 * q)) ≤ t1 := (Real.sqrt_le_left ht1).2 h1
  have hy : √(6 * ((n : ℝ) + 2 * h)) ≤ t2 := (Real.sqrt_le_left ht2).2 h2
  have hp : (8 * √(2 * (3 * (d : ℝ)) * (3 * q)) + √(6 * ((n : ℝ) + 2 * h))) ^ 2 ≤ (8 * t1 + t2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) hy) 2
  have hc0 : 0 ≤ (3 * (q : ℝ) + (n + 2 * h)) * μ := by positivity
  exact mul_le_mul hp h3 hc0 (by positivity)
theorem csearch_le (q n : ℕ) (μ μ' B : ℝ) (_h0 : 0 ≤ μ) (hμ : μ ≤ μ') (hB : (2 * (q : ℝ) + n) * μ' ≤ B) :
    (Common.Gains.counted q).search 2 n μ ≤ B := by
  simp only [Common.Gains.counted]; push_cast
  exact (mul_le_mul_of_nonneg_left hμ (by positivity)).trans hB
theorem ccollide_le (q n : ℕ) (μ B : ℝ) (h0 : 0 ≤ μ) (hB : (2 * (q : ℝ) + n) * (2 * q + n) * μ ≤ B) :
    (Common.Gains.counted q).collide 2 n μ ≤ B := by
  simp only [Common.Gains.counted]; push_cast
  have h1 : (2 * (q : ℝ) + n - 1) ≤ 2 * q + n := by linarith
  have h2 : 0 ≤ (2 * (q : ℝ) + n) := by positivity
  calc (2 * (q : ℝ) + n) * (2 * q + n - 1) / 2 * μ ≤ (2 * (q : ℝ) + n) * (2 * q + n) * μ := by
        rcases le_total 0 (2 * (q : ℝ) + n - 1) with hz | hz
        · have := mul_le_mul_of_nonneg_left h1 h2
          nlinarith
        · nlinarith
    _ ≤ B := hB

end Refine.MoulinMajorityFull
