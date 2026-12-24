import Refine.GlazeSamples.Proof.Tags.Math
import Refine.MoulinUnaided.Proof.Ring.Int192
import Refine.MoulinUnaided.Proof.CoreField
/-! # Lists by place, and the constants -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples

/-- The list has n entries, and entry i meets P i. -/
def All {α : Type} (l : List α) (n : ℕ) (P : ℕ → α → Prop) : Prop := l.length = n ∧ ∀ i (h : i < l.length), P i l[i]
variable {α : Type} {l : List α} {n : ℕ} {P P' : ℕ → α → Prop}
theorem All.mono (h : All l n P) (e : ∀ i < n, ∀ y, P i y → P' i y) : All l n P' := ⟨h.1, fun i hi => e i (h.1 ▸ hi) _ (h.2 i hi)⟩
theorem All.set (h : All l n P) {j : ℕ} {a : α} (ha : P' j a) (e : ∀ i < n, i ≠ j → ∀ y, P i y → P' i y) : All (l.set j a) n P' := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [List.length_set] at hi
  rw [List.getElem_set]; split
  · subst_vars; exact ha
  · exact e i (h.1 ▸ hi) (by omega) _ (h.2 i hi)
theorem All.push (h : All l n P) {a : α} (ha : P n a) : All (l ++ [a]) (n + 1) P := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [List.getElem_append]; split
  · exact h.2 i _
  · have : i = n := by have := h.1; simp at hi; omega
    simpa [this] using ha
theorem All.slice (h : All l n P) {a b : ℕ} (hb : b ≤ n) : All (l.slice a b) (b - a) fun i => P (a + i) := by
  have := h.1
  refine ⟨by simp [List.slice]; omega, fun i hi => ?_⟩
  simp only [List.slice, List.getElem_take, List.getElem_drop]
  exact h.2 _ _
theorem All.write (h : All l n P) {s : List α} {a m : ℕ} (hs : All s m fun i => P' (a + i)) (hb : a + m ≤ n) (e : ∀ i < n, i < a ∨ a + m ≤ i → ∀ y, P i y → P' i y) :
    All (l.setSlice! a s) n P' := by
  have := h.1; have := hs.1
  have q : l.setSlice! a s = l.take a ++ (s ++ l.drop (a + m)) := by
    simp only [List.setSlice!]; rw [show min s.length (l.length - a) = m by omega, List.take_of_length_le (l := s) (by omega), List.append_assoc]
  rw [q]
  refine ⟨by simp; omega, fun i hi => ?_⟩
  have la : (l.take a).length = a := by simp; omega
  have : i < n := by simp at hi; omega
  rw [List.getElem_append]; split
  · rw [List.getElem_take]; exact e i this (by omega) _ (h.2 i _)
  · rw [List.getElem_append]; split
    · have := hs.2 (i - (l.take a).length) (by omega)
      simpa only [show a + (i - (l.take a).length) = i by omega] using this
    · rw [List.getElem_drop]
      have := e i this (by omega) _ (h.2 i (by omega))
      simpa only [show a + m + (i - (l.take a).length - s.length) = i by omega] using this
theorem all_replicate {a : α} (h : ∀ i < n, P i a) : All (List.replicate n a) n P := ⟨by simp, fun i hi => by simpa using h i (by simpa using hi)⟩

theorem sec_new {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.new W x = ok x := rfl
theorem sec_deref {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem sec_mut {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
theorem columns_eq : params.COLUMNS = 20#usize := by unfold params.COLUMNS; rfl
theorem chunk_eq : params.CHUNK = 28#usize := by unfold params.CHUNK; rfl
theorem shifts_eq : params.SHIFTS = 256#usize := by unfold params.SHIFTS; rfl
theorem stride_eq : params.STRIDE = 97#usize := by unfold params.STRIDE; rfl
theorem step_eq : params.STEP = 11#u32 := by unfold params.STEP; rfl
theorem room : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
theorem cell_lt {c r n m : ℕ} (hc : c < m) (hr : r < n) : c * n + r < m * n :=
  (Nat.add_lt_add_left hr _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc)
theorem cell_div_mod {c r n : ℕ} (hr : r < n) : (c * n + r) / n = c ∧ (c * n + r) % n = r := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]; simp

end Refine.GlazeSamples.Tags
