import Glaze.Centred.JointTest.Proof.CosetMoment
-- A copy of `Glaze.Finer.JointTest.Witness.ToyTools` for lists of rows, files and three widths.
-- Facts from `JointTest.Proof.CosetMoment`.
/-! # Small facts for the toy: independent pairs -/
namespace JointTest.Proof
open Common Classical
open Finset hiding image
open scoped ENNReal
variable {β γ δ ι : Type} [Fintype ι]
theorem indep_map (p : ι → PMF β) (f : β → γ) : (indep p).map (fun d i => f (d i)) = indep fun i => (p i).map f := by
  ext x
  have e (d : ι → β) : ind ((fun i => f (d i)) = x) = ∏ i, ind (f (d i) = x i) := by
    by_cases h : (fun i => f (d i)) = x
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]
  rw [← mean_ind_eq, mean_map, indep_apply]
  simp only [e]
  rw [mean_indep_prod p fun i b => ind (f b = x i)]
  exact prod_congr rfl fun i _ => by rw [← mean_ind_eq, mean_map]
/-- Independent pairs, read through their first parts and one function of their second parts. -/
theorem map_pairs (r : ι → PMF (β × γ)) (g : (ι → γ) → δ) (w : ι → β) (v : δ) :
    (indep r).map (fun d => (fun i => (d i).1, g fun i => (d i).2)) (w, v) = ∑' n : ι → γ, (∏ i, r i (w i, n i)) * ind (g n = v) := by
  rw [← mean_ind_eq, mean_map, mean, ← (Equiv.arrowProdEquivProdArrow ι (fun _ => β) fun _ => γ).symm.tsum_eq, ENNReal.tsum_prod',
    tsum_eq_single w]
  · exact tsum_congr fun n => by rw [indep_apply]; exact congrArg _ (ind_congr (by simp [Equiv.arrowProdEquivProdArrow]))
  · intro w' h
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    rw [ind_neg fun e => h (congrArg Prod.fst e), mul_zero]
end JointTest.Proof
