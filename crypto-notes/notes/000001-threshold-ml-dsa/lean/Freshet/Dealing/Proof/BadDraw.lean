import Common.Tools.Mean
/-! # A uniform family of values meets sets named before it

The bad event of the preparation tests values that the lazy run draws only at its end (an honest lot's opening, a seed, a
master) against the points that the run's trace names. For a uniform family of values, one for each index, the chance
that some index's value lies in that index's set is at most the total size of the sets over the size of the space. -/
open Finset
open scoped BigOperators ENNReal
namespace Freshet.Dealing.BadDraw
open Common

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y]

/-- One coordinate of a uniform family is uniform. -/
theorem mean_unif_coord (i : ι) (g : Y → ℝ≥0∞) :
    mean (unif (ι → Y)) (fun ys => g (ys i)) = mean (unif Y) g := by
  classical
  let e : (ι → Y) ≃ Y × ({j // j ≠ i} → Y) := Equiv.piSplitAt i (fun _ => Y)
  have h1 : mean (unif (ι → Y)) (fun ys => g (ys i)) = mean (unif (ι → Y)) (fun ys => (fun p => g p.1) (e ys)) := rfl
  rw [h1, mean_unif_congr e (fun p => g p.1), mean_unif_prod]
  simp only [mean_const]

/-- **A uniform family meets its sets** with chance at most the total size of the sets over the size of the space. -/
theorem mean_unif_family_hit (S : ι → Finset Y) :
    mean (unif (ι → Y)) (fun ys => ind (∃ i, ys i ∈ S i)) ≤ ((∑ i, (S i).card : ℕ) : ℝ≥0∞) / Fintype.card Y := by
  classical
  have h := mean_ind_exists_le (univ : Finset ι) (unif (ι → Y)) (fun i ys => ys i ∈ S i)
  simp only [mem_univ, true_and] at h
  refine h.trans ?_
  have hc : ∀ i, mean (unif (ι → Y)) (fun ys => ind (ys i ∈ S i)) ≤ ((S i).card : ℝ≥0∞) / Fintype.card Y := by
    intro i
    rw [mean_unif_coord i (fun y => ind (y ∈ S i))]
    exact mean_unif_set (S i : Set Y) (S i).card (by simp [Set.encard_coe_eq_coe_finsetCard])
  calc ∑ i, mean (unif (ι → Y)) (fun ys => ind (ys i ∈ S i)) ≤ ∑ i, ((S i).card : ℝ≥0∞) / Fintype.card Y :=
        sum_le_sum fun i _ => hc i
    _ = ((∑ i, (S i).card : ℕ) : ℝ≥0∞) / Fintype.card Y := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]; push_cast; rfl
end Freshet.Dealing.BadDraw
