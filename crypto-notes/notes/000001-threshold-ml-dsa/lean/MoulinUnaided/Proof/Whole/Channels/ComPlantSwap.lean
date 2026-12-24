import Moulin.Proof.First.Mean
import MoulinUnaided.Proof.Whole.Channels.ComBase
open Common Moulin.Base
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset
open scoped ENNReal
variable {β γ : Type}

theorem mean_le_half [Fintype γ] (μ ν : PMF γ) {g : γ → ℝ≥0∞} (hg : ∀ u, g u ≤ 1) :
    mean μ g ≤ mean ν g + .ofReal ((∑ u, |(μ u).toReal - (ν u).toReal|) / 2) := by
  have one (μ : PMF γ) : ∑ u, (μ u).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun u _ => μ.apply_ne_top u, ← tsum_fintype (L := .unconditional _), μ.tsum_coe,
      ENNReal.toReal_one]
  have half : (∑ u, |(μ u).toReal - (ν u).toReal|) / 2 =
      ∑ u, (|(μ u).toReal - (ν u).toReal| + ((μ u).toReal - (ν u).toReal)) / 2 := by
    rw [← sum_div, sum_add_distrib, sum_sub_distrib, one, one, sub_self, add_zero]
  rw [half, ENNReal.ofReal_sum_of_nonneg fun u _ => by linarith [neg_abs_le ((μ u).toReal - (ν u).toReal)]]
  unfold mean
  rw [tsum_fintype, tsum_fintype, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  calc μ u * g u ≤ (ν u + (μ u - ν u)) * g u := by gcongr; exact le_add_tsub
    _ = ν u * g u + (μ u - ν u) * g u := add_mul _ _ _
    _ ≤ ν u * g u + (μ u - ν u) := by gcongr; exact mul_le_of_le_one_right' (hg u)
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.ofReal_toReal (μ.apply_ne_top u), ← ENNReal.ofReal_toReal (ν.apply_ne_top u),
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((μ u).toReal - (ν u).toReal)])
theorem flat_map_toReal [Fintype β] [Nonempty β] (f : β → γ) (u : γ) [DecidablePred (f · = u)] :
    ((unif β).map f u).toReal = #{r | f r = u} / Fintype.card β := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := u)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_mul_inv]
theorem swap_core [Fintype β] [Nonempty β] [Fintype γ] [AddCommGroup γ] (f0 : β → γ) (c : γ)
    [∀ u, DecidablePred (f0 · = u)] (g : γ → β → ℝ≥0∞) (hg : ∀ u r, g u r ≤ 1) :
    let a := mean (unif β) fun r => g (f0 r + c) r
    let b := mean (unif γ) fun u => mean (given (unif β) fun r => f0 r + c = u) (g u)
    let e := ENNReal.ofReal ((∑ u, |#{r | f0 r = u} / Fintype.card β - (1 : ℝ) / Fintype.card γ|) / 2)
    a ≤ b + e ∧ b ≤ a + e := by
  intro a b e
  have ha : a = mean ((unif β).map (f0 · + c)) fun u => mean (given (unif β) fun r => f0 r + c = u) (g u) :=
    mean_split _ (f0 · + c) g
  have sum : ∑ u, |((unif β).map (f0 · + c) u).toReal - (unif γ u).toReal| =
      ∑ u, |#{r | f0 r = u} / Fintype.card β - (1 : ℝ) / Fintype.card γ| := by
    refine (Fintype.sum_equiv (Equiv.addRight c) _ _ fun u => ?_).symm
    rw [flat_map_toReal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    simp only [Equiv.coe_addRight, add_left_inj]
  have one (u : γ) : mean (given (unif β) fun r => f0 r + c = u) (g u) ≤ 1 := mean_le_one _ (hg u)
  refine ⟨ha.trans_le ((mean_le_half _ _ one).trans_eq (by rw [sum])),
    (mean_le_half _ ((unif β).map (f0 · + c)) one).trans_eq ?_⟩
  rw [← ha, sum_congr rfl fun u _ => abs_sub_comm _ _, sum]
theorem swaps : Swaps := fun K x g hg => by
  have h := swap_core (com K 0) (com 0 x 0) g hg
  simp only [← com_shift] at h
  exact h
end MoulinUnaided.Whole.LatticeCommit
