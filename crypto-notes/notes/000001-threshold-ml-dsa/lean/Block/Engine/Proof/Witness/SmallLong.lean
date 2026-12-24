import Block.Engine.Proof.Tail
import MoulinUnaided.Proof.EngineWitness.SmallLong
open _root_.Common Common.Subgaussian Moulin.Base MoulinBlock.Engine Moulin.Sampler
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Tail.co_elems Tail.two_rpow_le cen_congr co_add co_cen co_smul co_sub cong_pos q π1 π2 π3)
export MoulinUnaided.Engine (Witness.Small.all_tail Witness.Small.count_tail Witness.Small.nz_tail Witness.Small.phase_sq
  Witness.Small.sq_le_total)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Small
open Classical Finset Real
open scoped ENNReal
open _root_.Common (gauss)
open _root_.Common.Subgaussian (pi)
open Moulin.Engine.Tail (elems)
variable {G : Setup} {ι : Type} [Fintype ι]
attribute [local irreducible] elems len2 co cen pos

theorem brief_of {ph : Fin 656 → O} (h : (len2 ph : ℝ) ≤ 2 ^ 118) : Brief ph := by
  have hT : (2 : ℝ) ^ 118 ≤ (2 ^ (59.05 : ℝ)) ^ 2 := by
    rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num), ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  refine ⟨h.trans (by norm_num), le_trans (Int.cast_le.2 ?_) (h.trans hT)⟩
  rw [Moulin.Engine.len2_eq, Moulin.Engine.len2_eq,
    ← sum_image (f := fun k => Moulin.Engine.lenSq (ph k)) (Fin.castLE_injective _).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Moulin.Engine.lenSq_nonneg _
theorem lost_zero {b : Fin 656 → ℤ} (hb : ∀ k, |b k| ≤ 4) {x : Fin 4 × Fin 16384 → ℤ} (hx : len2 (elems x) ≤ 1120 ^ 2)
    {z : Fin 656 × Fin 16384 → ℤ} (h1 : ∀ j, |(z j : ℝ)| ≤ 1688849860258569)
    (h2 : ∑ j, (if |(z j : ℝ)| ≤ 562949953416536 then 0 else 1 : ℝ) ≤ 50000) : Tail.lost (fun k => (b k : O)) x z = 0 := by
  have hs (i : Fin 16384) : |x (0, i)| ≤ 1120 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    refine le_trans ?_ hx
    rw [Tail.len2_co]
    simp only [Tail.co_elems]
    exact sq_le_total x (0, i)
  refine if_pos ⟨brief_of ?_, hx⟩
  rw [Tail.len2_co, Int.cast_sum]
  refine (sum_le_sum (g := fun j => 4480 ^ 2 + 1125899906846513 ^ 2 * if |(z j : ℝ)| ≤ 562949953416536 then 0 else 1) fun j _ => ?_).trans ?_
  · rw [cen_congr ((cong_pos Q _).of_dvd (show π0 ∣ Q from ⟨π1 * π2 * π3, by norm_num⟩)), co_sub, co_cen, co_add,
      ← zsmul_eq_mul, co_smul, Tail.co_elems, Tail.co_elems, Int.cast_pow]
    refine phase_sq ?_ (h1 j)
    rw [abs_mul]
    exact (mul_le_mul (hb _) (hs _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Tail.card_grid, ← mul_sum]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
    norm_num
theorem _root_.MoulinBlock.Engine.Witness.long_small (s : Crs G) (b : Fin 656 → ℤ) (hb : ∀ k, |b k| ≤ 4)
    (ha : ∀ k, s.a k = (b k : O)) : long false s ≤ 1 / 2 ^ 40 := by
  have two (k : ℕ) {e : ℝ} (h : k ≤ e) : exp (-e) ≤ 1 / 2 ^ k := by
    rw [exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by positivity)]
    refine le_trans ?_ (exp_le_exp.2 h)
    rw [← mul_one (k : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp (1 : ℝ)]) k
  have near : 2 * exp (-9) ≤ 1 / 256 := by linarith [two 9 (e := 9) (by norm_num)]
  have far := two 80 (e := 80) (by norm_num)
  have p1 : pow2 (-140) ≤ .ofReal (1 / 2 ^ 43) :=
    ENNReal.ofReal_le_ofReal ((Tail.two_rpow_le (e := 140) (by norm_num)).trans (by norm_num))
  have p2 := all_tail (ι := Fin 656 × Fin 16384) _ _ (nz_tail (a := 1688849860258569) (e := 80) (by norm_num) (by norm_num))
  have p3 := count_tail (ι := Fin 656 × Fin 16384) _ _ (by norm_num)
    ((nz_tail (a := 562949953416536) (e := 9) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal near)) 50000
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Tail.card_grid] at p2
  rw [Tail.card_grid] at p3
  replace p2 := p2.trans (ENNReal.ofReal_le_ofReal (q := 1 / 2 ^ 43) (by push_cast; linarith))
  replace p3 := p3.trans (ENNReal.ofReal_le_ofReal (q := 1 / 2 ^ 43)
    ((exp_le_exp.2 (by norm_num)).trans ((two 43 (e := 43) (by norm_num)).trans (by norm_num))))
  have main : long true s ≤ .ofReal (1 / 2 ^ 43) + (.ofReal (1 / 2 ^ 43) + .ofReal (1 / 2 ^ 43)) := by
    rw [Tail.long_eq, funext ha]
    refine le_trans (Moulin.Base.mean_mono _ (g' := fun x => (if len2 (elems x) ≤ 1120 ^ 2 then 0 else 1) +
      (.ofReal (1 / 2 ^ 43) + .ofReal (1 / 2 ^ 43))) fun x _ => ?_) ?_
    · have le1 (z) : Tail.lost (fun k => (b k : O)) x z ≤ 1 := by unfold Tail.lost; split_ifs <;> simp
      split_ifs with hx
      · rw [zero_add]
        refine le_trans ?_ (add_le_add p2 p3)
        rw [← Moulin.Base.mean_add]
        refine Moulin.Base.mean_mono _ fun z _ => ?_
        split_ifs with h1 h2
        · exact (lost_zero hb hx h1 h2).trans_le zero_le
        · exact (le1 z).trans le_add_self
        · exact (le1 z).trans le_self_add
        · exact (le1 z).trans le_self_add
      · exact (Moulin.Base.mean_le_one _ le1).trans le_self_add
    · rw [Moulin.Base.mean_add, Moulin.Base.mean_const]
      exact add_le_add (Tail.v_tail.trans p1) le_rfl
  refine (Tail.long_false s).trans ((mul_le_mul_right main _).trans ?_)
  rw [show (1 / 2 ^ 40 : ℝ≥0∞) = .ofReal (1 / 2 ^ 40) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le]; simp,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinBlock.Engine.Witness.Small
