import NistP.GoSmall.Words.PlanesChecked
import NistP.GoSmall.Words.PlanesSound
/-! # `touch`, for the calls that `sum` makes -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Planes
open Isa NistP.Word Isa.Word NistP.Edge.Sym

theorem mem_zip {α β} {l : List α} {k : List β} (e : l.length = k.length) {a} (h : a ∈ l) : ∃ b, (a, b) ∈ l.zip k := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨k[i], List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩

/-- The `k` arguments from number `first` on are digits for a table of `n` entries. -/
def Digits (first k n : Nat) (z : List W) : Prop := ∀ j, j < k → (z.getD (first + j) 0).toNat < 2 * n

/-- STATUS: `touch` ends without a panic and writes nothing. -/
theorem touch : ∀ e k n, (e, k, n) ∈ touches → ActsOn text (touchSum e k n 0) (Digits (e * n) k n) fun _ _ => True := fun e k n h => by
  obtain ⟨⟨f, g⟩, m⟩ := mem_zip (k := touched) (by decide +kernel) h
  have c := List.all_eq_true.1 touchedOk _ m
  simp only [touchOk, Bool.and_eq_true, ← text_eq] at c
  exact ActsOn.of c.2 (List.mem_singleton_self _) fun F hF x hx =>
    ⟨fun g e => by cases e; rw [hF _ f rfl]; exact noFault_sound c.1 F fun j hj => Nat.le_sub_one_of_lt (hx j hj), trivial⟩

end NistP.GoSmall.Words.Planes
