import LowerBounds.Reject.Masked.Rows.Proof.BestCounts
import LowerBounds.Reject.Masked.Rows.Proof.BestGram
import LowerBounds.Reject.Masked.Rows.Proof.AnyPlaceSmall
/-! # The counts on the best sharing -/
namespace LowerBounds.Reject.Masked.Rows

theorem bestRows_holds : BestRows := by
  intro T N k M D _ a ψ S P h hψ hB hS
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [Cell.best_three near_three hψ hB hS, Cell.best_seven gramSeven_holds (placedSeven_of gramSeven_holds) hψ hB hS,
    Cell.best_thirteen near_thirteen hψ hB hS, Cell.best_seventeen near_seventeen hψ hB hS]

end LowerBounds.Reject.Masked.Rows
