import Refine.GraupelReshare.Proof.Stored
import Refine.Graupel.Witness.Deploy
/-! # A record of tags loads under its name alone -/
noncomputable section
namespace Refine.GraupelReshare.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel_reshare
open Refine.Graupel.Stored
open Refine.Graupel.Witness (slice bytes_slice fits)

/-- Some record in range, sealed under a name, loads under this name and is refused under each other name. -/
def TagsOpen : Prop := ∀ nm : Std.Array U8 129#usize, ∃ x, KeptOk x ∧ ∃ y : Slice U8, y.length ≤ 2 ^ 24 ∧
  bytes y.val = sealed (bytes nm.val ++ keptBytes x) ∧ dealt.NewStored.unseal y nm ⦃ (∃ x', · = .Ok x' ∧ keptBytes x' = keptBytes x) ⦄ ∧
  ∀ other, other ≠ nm → dealt.NewStored.unseal y other ⦃ (∃ e, · = .Err e) ⦄
theorem tagsOpen : TagsOpen := fun nm => by
  let v : alloc.vec.Vec U8 := .from (.replicate 32 1#u8) (by rw [List.length_replicate]; exact fits (by decide))
  have lv : v.length = 32 * 1 := by rw [alloc.vec.Vec.length, alloc.vec.Vec.from_val, List.length_replicate]
  let x : NewStored := { handle := .repeat _ 0#u8, party := nm.val[128]'(by rw [nm.property]; decide), sent := ⟨v⟩, expected := ⟨v⟩ }
  have ok : KeptOk x := ⟨1, by decide, by decide, lv, lv⟩
  have ln (a : Std.Array U8 129#usize) : (bytes a.val).length = 129 := by rw [bytes_length]; exact a.property
  have l : (sealed (bytes nm.val ++ keptBytes x)).length ≤ 2 ^ 24 := by
    rw [sealed_length, List.length_append, ln, Mark.kept_length x 1 lv lv]; decide
  have e := bytes_slice _ (fits (l.trans (by decide)))
  have l' : (slice _ (fits (l.trans (by decide)))).length ≤ 2 ^ 24 := by rw [Slice.length, ← bytes_length, e]; exact l
  refine ⟨x, ok, _, l', e, spec_mono ((tagsAtRest nm).2 _ l') ?_, fun other ne => spec_mono ((tagsAtRest other).2 _ l') ?_⟩
  · rintro (x' | _) o
    · exact ⟨x', rfl, List.append_cancel_left (sealed_inj (o.2.2.trans e))⟩
    · exact (o.2 x ok (List.getElem?_eq_getElem _) e.symm).elim
  · rintro (x' | a) o
    · exact (ne (Std.Array.ext _ _ (bytes_injective (List.append_inj (sealed_inj (o.2.2.trans e)) (by rw [ln, ln])).1))).elim
    · exact ⟨a, rfl⟩
end Refine.GraupelReshare.Witness
