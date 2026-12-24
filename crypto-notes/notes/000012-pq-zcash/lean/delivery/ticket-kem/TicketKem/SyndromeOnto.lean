import TicketKem.ChaseFailure

/-! The syndrome map is onto. -/
open Finset BigOperators FiniteLaw

namespace TicketKem
open Chase

theorem hamSyn_surjective (r : ℕ) : Function.Surjective (hamSyn r) := by
  rintro ⟨a, b⟩
  refine ⟨Pi.single a 1 + Pi.single 0 (b - 1), ?_⟩
  rw [map_add]
  have e : ∀ (i : Fin r → ZMod 2) (c : ZMod 2), hamSyn r (Pi.single i c) = (c • i, c) := by
    intro i c
    refine Prod.ext ?_ ?_
    · show ∑ j, (Pi.single i c : (Fin r → ZMod 2) → ZMod 2) j • j = c • i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · show ∑ j, (Pi.single i c : (Fin r → ZMod 2) → ZMod 2) j = c
      simp
  rw [e, e]
  simp

#print axioms hamSyn_surjective
end TicketKem
