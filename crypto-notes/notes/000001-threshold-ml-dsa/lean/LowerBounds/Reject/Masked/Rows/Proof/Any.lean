import LowerBounds.Reject.Masked.Rows.Proof.AnyCounts
import LowerBounds.Reject.Masked.Rows.Proof.AnyPlaceSmall
import LowerBounds.Reject.Masked.Rows.Proof.AnyPlaceThirteen
/-! # The counts for all sharings in smaller groups -/
namespace LowerBounds.Reject.Masked.Rows

theorem anyRows_holds : AnyRows := by
  intro T N k M D _ a ψ P h hψ hS
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [Cell.any_three placed_three hψ hS, Cell.any_seven placed_seven hψ hS, Cell.any_thirteen placed_thirteen hψ hS]

end LowerBounds.Reject.Masked.Rows
