import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Avg
-- A copy of `Rime.Proof.Lemmas.Hybrids.Rg2D1`, cut to what is used here, with no constant changed.
open Common Common.Smoothing

namespace Rime.Lemmas.Hybrids.Rg2D
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul)
open Rime.Lemmas.Smoothing

theorem th_neg (u : ℝ) (t : Fq) : th u (-t) = th u t := by
  by_cases ht : t = 0
  · rw [ht, neg_zero]
  · unfold th
    haveI : NeZero t := ⟨ht⟩
    have hv : ((-t).val : ℝ) = (q : ℝ) - (t.val : ℝ) := by
      rw [ZMod.val_neg_of_ne_zero t]
      have := ZMod.val_lt t
      push_cast [le_of_lt this]
      ring
    rw [hv]
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-1))
    rw [← e.tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [e, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    congr 2
    push_cast
    ring

theorem prod_th_cj (u : ℝ) (b : Rq) : ∏ i, th u (cj b i) = ∏ i, th u (b i) := by
  have h1 : ∀ i, th u (cj b i) = th u (b (-i)) := by
    intro i
    unfold cj
    split_ifs with h
    · rw [h, neg_zero]
    · rw [th_neg]
  simp_rw [h1]
  exact Fintype.prod_equiv (Equiv.neg (Fin 256)) _ _ fun i => rfl

theorem zeta_pow_ne_one {i : ℕ} (h0 : 0 < i) (h1 : i < 256) : ((1753 : Fq) ^ 2) ^ i ≠ 1 := by
  intro h
  rw [← pow_mul] at h
  have := orderOf_dvd_of_pow_eq_one h
  rw [Smoothing.orderOf_zeta] at this
  omega

theorem sum_root_pow (i : Fin 256) :
    ∑ j : Fin 256, root j ^ (i : ℕ) = if i = 0 then 256 else 0 := by
  split_ifs with h
  · subst h; simp
  · have hi : 0 < (i : ℕ) := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · exact absurd (Fin.ext h0) h
      · exact h0
    have e : ∀ j : Fin 256, root j ^ (i : ℕ) = (1753 : Fq) ^ (i : ℕ) * (((1753 : Fq) ^ 2) ^ (i : ℕ)) ^ (j : ℕ) := by
      intro j
      simp only [root, ← pow_mul, ← pow_add]
      congr 1
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (((1753 : Fq) ^ 2) ^ (i : ℕ)) ^ j)]
    have hx := zeta_pow_ne_one hi i.2
    have hpow : ((((1753 : Fq) ^ 2) ^ (i : ℕ))) ^ 256 = 1 := by
      rw [← pow_mul, ← pow_mul, show 2 * ((i : ℕ) * 256) = 512 * i by ring, pow_mul]
      have : (1753 : Fq) ^ 512 = 1 := by rw [← Smoothing.orderOf_zeta]; exact pow_orderOf_eq_one _
      rw [this, one_pow]
    have hg := geom_sum_mul (((1753 : Fq) ^ 2) ^ (i : ℕ)) 256
    rw [hpow, sub_self] at hg
    have hne : ((1753 : Fq) ^ 2) ^ (i : ℕ) - 1 ≠ 0 := sub_ne_zero.2 hx
    rw [eq_zero_of_ne_zero_of_mul_right_eq_zero hne hg, mul_zero]

theorem sum_slots (z : Rq) : ∑ j, slots z j = 256 * z 0 := by
  unfold slots
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_root_pow]
  rw [Finset.sum_eq_single (0 : Fin 256)]
  · simp [mul_comm]
  · intro i _ hi; simp [hi]
  · simp

theorem rmul_zero_coeff (y x : Rq) : rmul y x 0 = ∑ j, cj y j * x j := by
  unfold rmul
  simp only [Matrix.mulVec, dotProduct, nega]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cj
  by_cases h : j = 0
  · subst h; simp
  · have hj : ¬ j ≤ 0 := by
      intro hle
      exact h (nonpos_iff_eq_zero.1 hle)
    rw [if_neg hj, if_neg h, zero_sub]

end Rime.Lemmas.Hybrids.Rg2D
