import LowerBounds.Leak.Proof.Clip
import LowerBounds.Leak.Proof.Refresh
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # The bounds at the sizes of ML-DSA-65 -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
attribute [local irreducible] Ball

/-- `a exp (-x) ≤ 1/k`, from a lower bound `n + r` on `x`. -/
theorem exp_small {a x : ℝ} (n : ℕ) (r : ℝ) (k : ℕ) (hk : 0 < k) (hr : 0 ≤ r) (hx : n + r ≤ x)
    (h : a * k ≤ 2.718 ^ n * (1 + r + r ^ 2 / 2)) : ENNReal.ofReal (a * Real.exp (-x)) ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (2.718 : ℝ) ^ n * (1 + r + r ^ 2 / 2) ≤ Real.exp x := by
    have h2 : (2.718 : ℝ) ^ n ≤ Real.exp n := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) n
    refine (mul_le_mul h2 (Real.quadratic_le_exp_of_nonneg hr) (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 hx
  have h3 : a * Real.exp (-x) ≤ 1 / k := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hk']; linarith
  refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hk']; simp

theorem observer65 : Observer65 := by
  intro Q St α P st ν y s hQ hν hs hv
  refine (averaging 6 49 Q 4 (2 ^ 18) (24500 ^ 2) St α P st ν y s (by norm_num) (by omega) (by norm_num) hν hs hv).trans ?_
  have hQ' : (2 : ℝ) ^ 30 ≤ Q := by exact_mod_cast hQ
  rw [bound, neg_div]
  refine exp_small 10 0.89 16 (by norm_num) (by norm_num) ?_ ?_
  · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  · norm_num

theorem insiders65 : Insiders65 := by
  intro Q T w St α P st ν y s hT hQ hν hs hw hsum
  have hT0 : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at hQ)
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hQ)
  obtain ⟨h, hh⟩ := insiders 6 49 Q 4 (2 ^ 18) T (24500 ^ 2) w St α P st ν y s (by norm_num) hQ0 hT0 (by norm_num) hν hs
    hw hsum
  refine ⟨h, hh.trans ?_⟩
  have h1 : (2 : ℝ) ^ 31 ≤ T * Q := by exact_mod_cast hQ
  have h2 : (T : ℝ) ≤ 100 := by exact_mod_cast hT
  have h3 : (0 : ℝ) < T := by exact_mod_cast hT0
  rw [bound, neg_div]
  refine exp_small 14 0 256 (by norm_num) le_rfl ?_ (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  push_cast
  refine le_of_mul_le_mul_left ?_ h3
  have e : ∀ x y z : ℝ, T * ((14 + 0) * (8 * (x / T) + y + z)) = 14 * (8 * x + T * (y + z)) := fun x y z => by
    field_simp; ring
  rw [e]
  norm_num at h1 ⊢
  linarith

theorem anyNonce65 : AnyNonce65 := by
  intro Q g St α P st ν y s hg hQ hν hs
  have h := anyNonce 5 49 Q 4 (2 ^ 19) g St α P st ν y s hg hν hs
  rw [neg_div, show (((2 ^ 19 : ℕ) : ℝ) + (49 : ℕ) * (4 : ℕ) + 1) = 2 ^ 19 + 197 by norm_num] at h
  refine h.trans (exp_small 12 0.2 64 (by norm_num) (by norm_num) ?_ (by norm_num))
  rw [le_div_iff₀ (by positivity)]; norm_num at hQ ⊢; linarith

/-- One coordinate of a uniform vector is uniform. -/
theorem mean_unif_coord {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i : ι) (f : β → ℝ) (h : ∀ b, 0 ≤ f b) :
    mean (unif (ι → β)) (fun v => ENNReal.ofReal (f (v i))) = ENNReal.ofReal ((∑ b, f b) / Fintype.card β) := by
  rw [mean_unif _ fun v => h _, ← Equiv.sum_comp (Equiv.funSplitAt i β).symm, Fintype.sum_prod_type,
    Fintype.card_congr (Equiv.funSplitAt i β), Fintype.card_prod]
  have hc : (Fintype.card ({j // j ≠ i} → β) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  congr 1
  simp only [Equiv.funSplitAt_symm_apply, dif_pos, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  push_cast
  field_simp

theorem sum_sq_range (a : ℝ) : ∀ n : ℕ, ∑ j ∈ range n, (a + j) ^ 2 = n * a ^ 2 + a * n * (n - 1) + (n - 1) * n * (2 * n - 1) / 6
  | 0 => by simp
  | n + 1 => by rw [sum_range_succ, sum_sq_range a n]; push_cast; ring

theorem boxInt_meanSq (ℓ : ℕ) (lo : ℤ) (w : ℕ) (i : Fin (ℓ * 256)) :
    mean (boxInt ℓ lo w) (fun y => ENNReal.ofReal ((y i : ℝ) ^ 2)) = ENNReal.ofReal
      (((w + 1) * lo ^ 2 + lo * (w + 1) * w + w * (w + 1) * (2 * w + 1) / 6) / (w + 1)) := by
  change mean (PMF.map _ _) _ = _
  rw [mean_map]
  have := mean_unif_coord (ι := Fin (ℓ * 256)) i (fun b : Fin (w + 1) => ((lo + (b.val : ℤ) : ℤ) : ℝ) ^ 2) fun _ => sq_nonneg _
  convert this using 3
  · push_cast
    rw [Fin.sum_univ_eq_sum_range (fun j => ((lo : ℝ) + j) ^ 2), sum_sq_range]; push_cast; ring
  · simp

theorem size_boxInt {ℓ : ℕ} {lo : ℤ} {w B : ℕ} (h1 : -(B : ℤ) ≤ lo) (h2 : lo + w ≤ B) {y : Vec ℓ ℤ}
    (hy : y ∈ (boxInt ℓ lo w).support) : size y ≤ B := by
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  refine Finset.sup_le fun i _ => ?_
  have := (v i).2
  change (lo + ((v i).val : ℤ)).natAbs ≤ B
  omega

theorem stock65 : Stock65 := by
  intro Q ν s hQ hν hb hs
  have hv : stockNonce.MeanSq id 91625968982 := fun st i => by
    change mean (PMF.map _ _) _ ≤ _
    rw [mean_map]
    refine (boxInt_meanSq 5 _ _ i).le.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h := averaging 5 49 Q 4 (2 ^ 19) 91625968982 Unit _ stockNonce () ν id s (by norm_num) (by omega) (by norm_num)
    hν hs hv
  rw [← PMF.toOuterMeasure_apply_inter_support]
  refine (MeasureTheory.measure_mono ?_).trans (h.trans ?_)
  · rintro L ⟨hne, hL⟩
    refine ⟨hne, fun p hp => ?_⟩
    obtain ⟨h1, st, st', h2⟩ := mem_of_mem_run _ _ _ _ L hL p hp
    obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
    exact ⟨hb _ h1, (congrArg Prod.fst e) ▸ size_boxInt (by norm_num) (by norm_num) hy⟩
  · have hQ' : (2 : ℝ) ^ 37 ≤ Q := by exact_mod_cast hQ
    rw [bound, neg_div]
    refine exp_small 9 0 3 (by norm_num) le_rfl ?_ (by norm_num)
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith

end LowerBounds.Leak
