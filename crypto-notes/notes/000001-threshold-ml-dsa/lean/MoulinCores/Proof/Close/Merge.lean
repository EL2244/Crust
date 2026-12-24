import Common.Tools.Mean

/-! # Two uniform vectors, merged along a set of places -/
noncomputable section
namespace MoulinCores.Close
open Common Function Classical
variable {ι β γ : Type} [Fintype ι] [Fintype β] [Nonempty β]

/-- `w` on the places that meet `P`, and `w'` elsewhere. -/
def merge (P : ι → Prop) (w w' : ι → β) : ι → β := fun i => if P i then w i else w' i
/-- The merge of two independent uniform vectors is uniform. -/
theorem unif_merge (P : ι → Prop) (F : (ι → β) → PMF γ) :
    ((unif (ι → β)).bind fun w => (unif (ι → β)).bind fun w' => F (merge P w w')) = (unif (ι → β)).bind F := by
  let e : (ι → β) × (ι → β) ≃ (ι → β) × (ι → β) := Involutive.toPerm (fun z => (merge P z.1 z.2, merge P z.2 z.1)) fun z => by
    ext i <;> by_cases h : P i <;> simp [merge, h]
  refine ext_mean fun g => ?_
  have := mean_unif_equiv e fun z => mean (F z.1) g
  simp only [mean_unif_prod, mean_const] at this
  simp only [mean_bind]
  exact this

end MoulinCores.Close
