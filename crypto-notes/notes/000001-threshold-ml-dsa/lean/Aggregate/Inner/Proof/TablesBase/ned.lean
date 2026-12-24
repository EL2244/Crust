import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Inner.Proof.TablesBase.Size10All
import Aggregate.Inner.Proof.TablesBase.Size12All
import Aggregate.Inner.Proof.TablesBase.Size8All
import Aggregate.Inner.Statement.RingPinned
open Aggregate.Iop.Fields Aggregate.Iop.Inner.Tables

open Finset

namespace Aggregate.Iop.Inner

theorem pinned_tables : PinnedTablesStmt := by
  intro c hc ids₁ l s msg hs hb hi
  have h1 : β 0 = 1 := (Fields.words.2.2.2.1 0).trans (pow_zero _)
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · have h := tested8.ok_means β h1 l hs hb
    exact ⟨⟨by simp [pinnedInner], h.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by decide +kernel : max 3 (Nat.clog 2 9077) = 14), rfl, rfl, rfl, rfl, hi⟩,
      fun hC => ⟨h.2 hC.2, tested8.solves β h1 l hC hb rfl⟩⟩
  · have h := tested10.ok_means β h1 l hs hb
    exact ⟨⟨by simp [pinnedInner], h.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by decide +kernel : max 3 (Nat.clog 2 11445) = 14), rfl, rfl, rfl, rfl, hi⟩,
      fun hC => ⟨h.2 hC.2, tested10.solves β h1 l hC hb rfl⟩⟩
  · have h := tested12.ok_means β h1 l hs hb
    exact ⟨⟨by simp [pinnedInner], h.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by decide +kernel : max 3 (Nat.clog 2 15861) = 14), rfl, rfl, rfl, rfl, hi⟩,
      fun hC => ⟨h.2 hC.2, tested12.solves β h1 l hC hb rfl⟩⟩

end Aggregate.Iop.Inner
