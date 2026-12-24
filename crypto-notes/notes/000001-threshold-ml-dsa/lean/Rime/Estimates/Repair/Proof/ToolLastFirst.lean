import Rime.Estimates.Repair.Proof.ToolLastMid
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type}

abbrev cup {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (w : Option (V z)) : Tab V := update T z w
theorem upd_self {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (w : Option (V z)) : cup T z w z = w := update_self ..
theorem agree_upd {Z : Type} {V : Z → Type} (T : Tab V) (z : Z) (w : Option (V z)) : Agree (· = z) (cup T z w) T :=
  fun y hy => update_of_ne hy _ _
theorem fresh_key {s : Book K L D} {T : Tb L D} (h : Fresh s T) (l : L) (w : Option Dig) :
    Fresh (s.add l) (cup T (.inl l) w) := by
  refine ⟨fun l' hl' => ?_, fun l' d' h' => upd_none (h.2 l' d' h') (by simp) _⟩
  have n : l' ∉ s.keys ∧ l' ≠ l := by simpa [mem_add, not_or] using hl'
  exact upd_none (h.1 l' n.1) (by simpa using Ne.symm n.2) _
theorem fresh_add {s : Book K L D} {T : Tb L D} (h : Fresh s T) (l : L) : Fresh (s.add l) T :=
  ⟨fun l' hl' => h.1 l' fun m => hl' (mem_add.mpr (.inl m)), h.2⟩
theorem fresh_inl {s : Book K L D} {T : Tb L D} (h : Fresh s T) {l : L} (hl : l ∈ s.keys) (w : Option Dig) :
    Fresh s (cup T (.inl l) w) :=
  ⟨fun l' hl' => upd_none (h.1 l' hl') (fun e => hl' (by simp only [Sum.inl.injEq] at e; exact e ▸ hl)) _, fun l' d' h' => upd_none (h.2 l' d' h') (by simp) _⟩
theorem fresh_made {s : Book K L D} {T : Tb L D} (h : Fresh s T) {l : L} {d : D} (hl : l ∈ s.keys) (q : K.CT × Key) :
    Fresh { s with made := s.made ++ [(l, d, q)] } T :=
  ⟨h.1, fun l' d' h' => h.2 l' d' (again_snoc h').1⟩
theorem fresh_coins {s : Book K L D} {T : Tb L D} (h : Fresh s T) {l : L} {d : D} (q : K.CT × Key) (w : Option (Key × Key)) :
    Fresh { s with made := s.made ++ [(l, d, q)] } (cup T (.inr (l, d)) w) := by
  refine ⟨fun l' hl' => upd_none (h.1 l' hl') (by simp) _, fun l' d' h' => ?_⟩
  obtain ⟨h1, n⟩ := again_snoc h'
  exact upd_none (h.2 l' d' h1) (fun e => n (by simp only [Sum.inr.injEq, Prod.mk.injEq] at e; exact ⟨e.1, e.2⟩)) _
theorem fresh_seen {s : Book K L D} {T : Tb L D} (h : Fresh s T) (q : L × K.CT) : Fresh { s with seen := q :: s.seen } T := h
end Rime.Estimates.Repair.Last
