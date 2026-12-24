import Aggregate.Inner.Proof.Tables.Size10All
import Aggregate.Inner.Proof.Tables.Size12All
import Aggregate.Inner.Proof.Tables.Size8All
import Aggregate.Inner.Proof.Verifier.Mod
import Aggregate.Inner.Statement.Pinned
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Mod.Tables

open Finset
open Aggregate.Iop.Inner (pins8 pins10 pins12)

namespace Aggregate.Iop.Mod

theorem len_eq (c : Pins × Inner.Tables.Tabs) (ids l s msg) (h : c.2.n = c.1.n)
    (h' : c.2.nq = c.1.t) : (pinnedInner c ids l s msg).M.len =
      itemLen pinned (pinnedInner c ids l s msg).pins.n (pinnedInner c ids l s msg).pins.t :=
  congrArg₂ (itemLen pinned) h h'

theorem pinned_tables : PinnedTablesStmt := by
  intro c hc ids₁ l s msg hs hb hi
  have h1 : β 0 = 1 := (Fields.words.2.2.2.1 0).trans (pow_zero _)
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · have h := tested8.ok_means β h1 l hs hb
    exact ⟨⟨by simp [pinnedInner], h.1, rfl, rfl, rfl, rfl, rfl, rfl,
      machine_lines.2 pins8 (by simp) _ rfl rfl rfl rfl
        (by decide +kernel : max 3 (Nat.clog 2 9077) = 14) rfl,
      congrArg₂ nItems rfl rfl, len_eq _ _ _ _ _ rfl rfl, rfl, hi⟩,
      fun hC => ⟨h.2 hC.2, tested8.solves β h1 l hC hb rfl⟩⟩
  · have h := tested10.ok_means β h1 l hs hb
    exact ⟨⟨by simp [pinnedInner], h.1, rfl, rfl, rfl, rfl, rfl, rfl,
      machine_lines.2 pins10 (by simp) _ rfl rfl rfl rfl
        (by decide +kernel : max 3 (Nat.clog 2 11445) = 14) rfl,
      congrArg₂ nItems rfl rfl, len_eq _ _ _ _ _ rfl rfl, rfl, hi⟩,
      fun hC => ⟨h.2 hC.2, tested10.solves β h1 l hC hb rfl⟩⟩
  · have h := tested12.ok_means β h1 l hs hb
    exact ⟨⟨by simp [pinnedInner], h.1, rfl, rfl, rfl, rfl, rfl, rfl,
      machine_lines.2 pins12 (by simp) _ rfl rfl rfl rfl
        (by decide +kernel : max 3 (Nat.clog 2 15861) = 14) rfl,
      congrArg₂ nItems rfl rfl, len_eq _ _ _ _ _ rfl rfl, rfl, hi⟩,
      fun hC => ⟨h.2 hC.2, tested12.solves β h1 l hC hb rfl⟩⟩

theorem pinned_sound : PinnedStmt := fun c hc ids₁ l s msg f₁ hs hb hi hm hg =>
  have h := pinned_tables c hc ids₁ l s msg hs hb hi
  base_sound _ f₁ h.1 (fun hC => ⟨(h.2 hC).1, hm hC⟩) hg

theorem pinned_live : PinnedLiveStmt := fun c hc ids₁ l s msg a f₁ hb hi hC =>
  have h := pinned_tables c hc ids₁ l s msg
    (lt_of_le_of_lt hC.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))) hb hi
  base_live _ a f₁ h.1 hC (h.2 hC).2

theorem pinned_all : PinnedTablesStmt ∧ PinnedStmt ∧ PinnedLiveStmt :=
  ⟨pinned_tables, pinned_sound, pinned_live⟩

end Aggregate.Iop.Mod
