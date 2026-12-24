import Moulin.Engine.Setup
open Moulin.Engine
noncomputable section
namespace Moulin.Base
open Classical Finset Polynomial
open scoped ENNReal
variable {G : Setup}

theorem mem_honest {P : Finset (Party G)} {j : Party G} : j ∈ honest P ↔ j ∈ P \ G.C := mem_sort _
theorem head_honest {P : Finset (Party G)} {h : Party G} (hh : (honest P).head? = some h) :
    h ∈ P \ G.C ∧ ∀ j ∈ P \ G.C, h ≤ j := by
  obtain ⟨l, e⟩ := List.head?_eq_some_iff.1 hh
  have hs : (honest P).Pairwise (· ≤ ·) := pairwise_sort _ _
  refine ⟨mem_honest.1 (by simp [e]), fun j hj => ?_⟩
  rw [← mem_honest, e, List.mem_cons] at hj
  rw [e, List.pairwise_cons] at hs
  exact hj.elim (fun e => e.ge) (hs.1 j)

end Moulin.Base
