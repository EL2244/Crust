import Aggregate.Unregistered.Proof.Inner.Tables10All
import Aggregate.Unregistered.Proof.Inner.Tables6All
import Aggregate.Unregistered.Proof.Inner.Tables8All
import Aggregate.Unregistered.Statement.Inner.Pinned
open Aggregate.Iop.Fields

open Finset

namespace Aggregate.Iop.Inner.Any

theorem pinned_tables : PinnedTablesStmt := by
  refine ⟨by decide +kernel, by decide +kernel, fun c hc ids₁ l hl hi => ?_⟩
  have h1 : β 0 = 1 := (Fields.words.2.2.2.1 0).trans (pow_zero _)
  have hs : 16 ≤ 2 ^ c.1.n → 16 < l.s ∧ l.s ≤ 2 ^ c.1.n := fun h => by
    have := hl.1
    have := hl.2
    unfold Circuit.Unregistered.KOk.KInner.s
    omega
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · have h := hs (by decide)
    exact ⟨⟨by simp [pinnedInner], Pin.tested6.ok β h.2, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, (by decide +kernel : max 3 (Nat.clog 2 6981) = 13), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, h⟩, hi⟩,
      Pin.tested6.means β h1 h.2, Pin.tested6.solves β h1 h.2 rfl⟩
  · have h := hs (by decide)
    exact ⟨⟨by simp [pinnedInner], Pin.tested8.ok β h.2, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, (by decide +kernel : max 3 (Nat.clog 2 7813) = 13), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, h⟩, hi⟩,
      Pin.tested8.means β h1 h.2, Pin.tested8.solves β h1 h.2 rfl⟩
  · have h := hs (by decide)
    exact ⟨⟨by simp [pinnedInner], Pin.tested10.ok β h.2, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, (by decide +kernel : max 3 (Nat.clog 2 9157) = 14), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, h⟩, hi⟩,
      Pin.tested10.means β h1 h.2, Pin.tested10.solves β h1 h.2 rfl⟩

end Aggregate.Iop.Inner.Any
