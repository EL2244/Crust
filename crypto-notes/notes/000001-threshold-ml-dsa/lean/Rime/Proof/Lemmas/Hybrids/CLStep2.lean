import Rime.Proof.Lemmas.Hybrids.CLPsi
import Rime.Proof.Lemmas.Hybrids.CLStep

open Finset Matrix

namespace Rime.Lemmas.Hybrids.C
open Common.Smoothing (nega rmul)
open Rime.Lemmas.SampleInBall (ball mem_ball)
set_option maxRecDepth 8000

lemma uOf_nonneg (cut : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) (a : Array ℤ) (hcut : 0 ≤ cut (k - 2)) :
    0 ≤ uOf cut k a := by
  unfold uOf
  have h1 : (0 : ℤ) ≤ (k - 1 : ℤ) := by omega
  have h2 := ctOf_nonneg cut k a hcut
  have h3 : 0 ≤ ∑ j ∈ (univ : Finset (Fin 128)).erase 0, posZ (2 * |(eOf a).getD j 0| - ctOf cut k a) :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg (by norm_num) h3)

lemma shr_add_one_gt (x : ℤ) (n : ℕ) : (x : ℝ) / 2 ^ n < (shr x n : ℝ) + 1 := by
  unfold shr
  have h2 : (0 : ℤ) < 2 ^ n := by positivity
  have := Int.lt_ediv_add_one_mul_self x h2
  have hc : (x : ℝ) < ((x / 2 ^ n : ℤ) + 1 : ℤ) * (2 ^ n : ℤ) := by exact_mod_cast this
  push_cast at hc
  rw [div_lt_iff₀ (by positivity)]; linarith

lemma shr_le (x : ℤ) (n : ℕ) : (shr x n : ℝ) ≤ (x : ℝ) / 2 ^ n := by
  unfold shr
  have h2 : (0 : ℤ) < 2 ^ n := by positivity
  have := Int.ediv_mul_le x h2.ne'
  have hc : ((x / 2 ^ n : ℤ) : ℝ) * ((2 ^ n : ℤ) : ℝ) ≤ x := by exact_mod_cast this
  push_cast at hc
  rw [le_div_iff₀ (by positivity)]; linarith

theorem theta_step (cut : ℕ → ℤ) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 49) (a : Array ℤ) (hcut : 0 ≤ cut (k - 2))
    (hu : uOf cut k a ≤ 8 * ONE) :
    psi ((uOf cut k a : ℝ) / 2 ^ 30) ≤ (scOf cut k a : ℝ) * (257 - k : ℕ) / 2 ^ 31 := by
  have hu0 := uOf_nonneg cut k (by omega) a hcut
  have hp := psiZ_ge hu0 hu
  have hp0 := psiZ_nonneg hu0
  refine hp.trans ?_
  set m : ℤ := 256 - k + 1 with hm
  have hmpos : (0 : ℤ) < m := by omega
  have hmR : ((257 - k : ℕ) : ℝ) = (m : ℝ) := by rw [hm]; push_cast [Nat.cast_sub (by omega : k ≤ 257)]; ring
  set q : ℤ := (2 : ℤ) ^ 40 / m with hq
  have hq1 : ((2 : ℝ) ^ 40) < ((q + 1 : ℤ) : ℝ) * m := by
    have := Int.lt_ediv_add_one_mul_self ((2 : ℤ) ^ 40) hmpos
    exact_mod_cast this
  have hsc : (2 * (psiZ (uOf cut k a) : ℝ) * ((q + 1 : ℤ) : ℝ)) / 2 ^ 40 < (scOf cut k a : ℝ) := by
    have := shr_add_one_gt (2 * psiZ (min (uOf cut k a) (8 * ONE)) * (q + 1)) 40
    rw [min_eq_left hu] at this
    unfold scOf; rw [min_eq_left hu]
    push_cast at this ⊢
    exact this
  rw [hmR]
  have hmR0 : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hpz : (0 : ℝ) ≤ (psiZ (uOf cut k a) : ℝ) := by exact_mod_cast hp0
  have key : (psiZ (uOf cut k a) : ℝ) * 2 ^ 40 ≤ (psiZ (uOf cut k a) : ℝ) * (((q + 1 : ℤ) : ℝ) * m) :=
    mul_le_mul_of_nonneg_left hq1.le hpz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hsc, key]

end Rime.Lemmas.Hybrids.C
