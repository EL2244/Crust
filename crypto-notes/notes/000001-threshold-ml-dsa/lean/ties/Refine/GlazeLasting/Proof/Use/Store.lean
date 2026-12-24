import Refine.GlazeLasting.Statement.Store
import Rust.Std.Spec
/-! # The laws on a loaded store as steps -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical

section
variable [L : Store.Laws]
@[step] theorem Store.name_use : type_of% (@Store.Laws.name L) := @Store.Laws.name L
@[step] theorem Store.form_use : type_of% (@Store.Laws.form L) := @Store.Laws.form L
@[step] theorem Store.marked_use : type_of% (@Store.Laws.marked L) := @Store.Laws.marked L
@[step] theorem Store.loadName_use : type_of% (@Store.Laws.loadName L) := @Store.Laws.loadName L
@[step] theorem Store.serves_use : type_of% (@Store.Laws.serves L) := @Store.Laws.serves L
@[step] theorem Store.admits_use : type_of% (@Store.Laws.admits L) := @Store.Laws.admits L
@[step] theorem Store.mark_use : type_of% (@Store.Laws.mark L) := @Store.Laws.mark L
@[step] theorem Store.written_use : type_of% (@Store.Laws.written L) := @Store.Laws.written L
@[step] theorem Store.toward_use : type_of% (@Store.Laws.toward L) := @Store.Laws.toward L
@[step] theorem Store.bytes_use : type_of% (@Store.Laws.bytes L) := @Store.Laws.bytes L
end
theorem need_then {β} (p : Prop) (e) (f : Unit → Except error.Abort β) : need p e >>= f = if p then f () else .error e := by
  unfold need; split <;> rfl
theorem need_ok {p : Prop} {e} : need p e = .ok () ↔ p := by unfold need; split <;> simp [*]
theorem Loaded.mark_store (l : Loaded) (p f) : (l.mark p f).2.store = l.store := rfl
theorem Loaded.admits_ok {l : Loaded} {load set} : l.admits load set = .ok () ↔ load = l.load ∧ ¬ l.owed ∧ ∀ j ∈ set, j < l.store.n ∧ ¬ l.marks.testBit j := by
  simp only [Loaded.admits, need_then]
  split_ifs with a b c
  · simp [b]
  · exact need_ok.trans ⟨fun h => ⟨a, b, fun j m => ⟨c j m, h j m⟩⟩, fun h j m => (h.2.2 j m).2⟩
  · exact iff_of_false nofun fun h => c fun j m => (h.2.2 j m).1
  · simp [a]
/-- The place of a partner j lies below n - 1. -/
theorem IsLoaded.place_lt {L l j} (h : IsLoaded L l) (hj : j < l.store.n) (ne : j ≠ l.store.party) : l.place j < l.store.n - 1 := by
  have := h.store.fine.counts; unfold Loaded.place; split <;> omega
end Refine.GlazeLasting
