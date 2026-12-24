import Rime.Proof.Lemmas.Gaussian.HintPeelB

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.GaussianHints.Peel
open Rime.Lemmas.Hybrids (DG wP cond Nd nsq)
open Rime.Lemmas.Hybrids.GP (Nw Cn cosum SmA Nw_eq cosum_mem wd wd_one)

set_option linter.unusedSectionVars false

variable {ι G κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]

theorem sum_option (Ab : (ι → ℤ) →+ G) (o : Option κ → G) (g : Option κ → (ι → ℤ) → ℝ≥0∞) (p : κ → G)
    (R : ι → ℤ) :
    ∑' r : Option κ → ι → ℤ, (if (p, R) = ((fun j => Ab (r (some j)) - o (some j)), ∑ j, r j)
      then ∏ j, g j (r j) else 0) =
    ∑' t : κ → ι → ℤ, if p = (fun j => Ab (t j) - o (some j))
      then g none (R - ∑ j, t j) * ∏ j, g (some j) (t j) else 0 := by
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Option κ => ι → ℤ)).symm.tsum_eq, ENNReal.tsum_prod',
    ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  simp only [Equiv.piOptionEquivProd_symm_apply, Fintype.sum_option, Fintype.prod_option, Prod.mk.injEq]
  by_cases hp : p = fun j => Ab (t j) - o (some j)
  · have e : ∀ a : ι → ℤ, (R = a + ∑ j, t j) ↔ a = R - ∑ j, t j := fun a => by
      constructor <;> intro h <;> rw [h] <;> abel
    simp only [hp, true_and, if_true, e]
    rw [tsum_ite_eq]
  · simp [hp]

theorem sum_kappa (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (v : κ → ι → ℝ) (w : κ → G) (v0 : ι → ℝ) (R : ι → ℤ) :
    ∑' t : κ → ι → ℤ, (∏ j, if Ab (t j) = w j then Nw s (-v j) (t j) else 0) * Nw s (-v0) (R - ∑ j, t j) =
      Sf Ab s (Fintype.card κ) (fun i => v ((Fintype.equivFin κ).symm i))
        (fun i => w ((Fintype.equivFin κ).symm i)) v0 R := by
  set e := Fintype.equivFin κ
  unfold Sf
  rw [← (e.arrowCongr (Equiv.refl (ι → ℤ))).tsum_eq]
  refine tsum_congr fun t => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  congr 1
  · exact (e.symm.prod_comp fun j => if Ab (t j) = w j then Nw s (-v j) (t j) else 0).symm
  · congr 2
    exact (e.symm.sum_comp t).symm

theorem map_pair_apply {α β : Type} (q : PMF β) (a a' : α) (b : β) :
    (q.map fun r => (a', r)) (a, b) = if a = a' then q b else 0 := by
  rw [PMF.map_apply]
  by_cases h : a = a'
  · subst h; simp only [Prod.mk.injEq, true_and, if_true, @eq_comm _ b]
    exact tsum_ite_eq b _
  · simp [h]

end Rime.Lemmas.GaussianHints.Peel
