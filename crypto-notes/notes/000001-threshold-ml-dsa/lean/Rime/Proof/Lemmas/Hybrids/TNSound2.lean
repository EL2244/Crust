import Rime.Proof.Lemmas.Hybrids.TNCheck
import Rime.Proof.Lemmas.Renyi.NumDefs

open Real

namespace Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.RenyiNumbers (phi phi_pos ratF rup rdn le_rup rdn_le affine_le phi_le_exp)

lemma expLow_le {t : ℚ} (ht : 0 ≤ t) : (expLow t : ℝ) ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg (x := (t : ℝ)) (by exact_mod_cast ht) 16
  unfold expLow
  push_cast
  exact h

lemma exp_le_expUp1 {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ (expUp1 x : ℝ) := by
  have h := Real.exp_bound' (x := (x : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) (n := 12) (by norm_num)
  unfold expUp1
  push_cast
  refine h.trans (le_of_eq ?_)
  norm_num

lemma expLowZ_le (t : ℚ) : (expLowZ t : ℝ) ≤ Real.exp t := by
  unfold expLowZ
  split_ifs with h
  · exact expLow_le h
  · push Not at h
    set m := ⌊-t⌋₊ with hm
    have hm0 : (m : ℚ) ≤ -t := Nat.floor_le (by linarith)
    have hm1 : -t < m + 1 := Nat.lt_floor_add_one (-t)
    set x := -t - m with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    have hx1 : x ≤ 1 := by rw [hx]; linarith
    have hup := exp_le_expUp1 hx0 hx1
    have hupos : (0 : ℝ) < expUp1 x := lt_of_lt_of_le (Real.exp_pos _) hup
    have he : Real.exp (t : ℝ) = Real.exp (-1) ^ m * Real.exp (-(x : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [hx]; push_cast; ring
    rw [he]
    push_cast
    rw [div_eq_mul_inv]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · refine pow_le_pow_left₀ (by norm_num) ?_ m
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    · rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hup

lemma FC_le {k L Cp ye : ℝ} (hCp : Cp * (7978847 / 20000000) ≤ Real.exp ye) :
    phi k / Real.exp L * Cp ≤ Real.exp (ye - k ^ 2 / 2 - L) := by
  rcases le_or_gt Cp 0 with h | h
  · have : phi k / Real.exp L * Cp ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (phi_pos k).le (Real.exp_pos L).le) h
    exact this.trans (Real.exp_pos _).le
  · have hphi := phi_le_exp k
    have e : Real.exp (ye - k ^ 2 / 2 - L) = Real.exp (-k ^ 2 / 2) * Real.exp ye / Real.exp L := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [e, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (Real.exp_pos L)]
    have h1 : phi k * Cp ≤ Real.exp (-k ^ 2 / 2) * (7978847 / 10000000 / 2) * Cp :=
      mul_le_mul_of_nonneg_right hphi h.le
    have h2 : Real.exp (-k ^ 2 / 2) * (7978847 / 10000000 / 2) * Cp
        = Real.exp (-k ^ 2 / 2) * (Cp * (7978847 / 20000000)) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hCp (Real.exp_pos _).le)

end Rime.Lemmas.Hybrids.TN
