import Refine.LargeEngine.Statement.Check
import Refine.LargeEngine.Proof.Calls
import Refine.LargeEngine.Proof.CheckCalls
import Refine.LargeEngine.Proof.Chk
/-! # Lists whose items stand for values -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

/-- The list has n items, and item i stands for f i. -/
def Are {α β : Type} (r : α → β → Prop) (l : List α) (n : ℕ) (f : ℕ → β) : Prop := l.length = n ∧ ∀ i (h : i < l.length), r l[i] (f i)

variable {α β : Type} {r : α → β → Prop} {l : List α} {n : ℕ} {f g : ℕ → β}
theorem Are.nil : Are r [] 0 f := ⟨rfl, fun _ h => absurd h (by simp)⟩
theorem Are.mono {r' : α → β → Prop} (h : Are r l n f) (e : ∀ i < n, ∀ x, r x (f i) → r' x (g i)) : Are r' l n g :=
  ⟨h.1, fun i hi => e i (h.1 ▸ hi) _ (h.2 i hi)⟩
theorem Are.congr (h : Are r l n f) (e : ∀ i < n, f i = g i) : Are r l n g := h.mono fun i hi _ p => e i hi ▸ p
theorem Are.of_forall {m : List β} (h : List.Forall₂ r l m) (d : β) : Are r l m.length (m.getD · d) :=
  ⟨h.length_eq, fun i hi => by
    have := h.length_eq
    beta_reduce
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (List.forall₂_iff_get.1 h).2 i hi (by omega)⟩
theorem Are.forall_of {m : List β} (h : Are r l n f) (hn : m.length = n) (e : ∀ i (hi : i < m.length), f i = m[i]) : List.Forall₂ r l m :=
  List.forall₂_iff_get.2 ⟨h.1.trans hn.symm, fun i h1 h2 => by simpa [← e i h2] using h.2 i h1⟩
theorem Are.forall (h : Are r l n f) : List.Forall₂ r l ((List.range n).map f) := h.forall_of (by simp) fun i _ => by simp
theorem Are.of_map (h : List.Forall₂ r l ((List.range n).map f)) : Are r l n f :=
  ⟨by simpa using h.length_eq, fun i hi => by
    have e : l.length = n := by simpa using h.length_eq
    simpa using (List.forall₂_iff_get.1 h).2 i hi (by simpa [← e])⟩
theorem Are.forall_getD {m : List β} {d : β} (h : Are r l m.length (m.getD · d)) : List.Forall₂ r l m :=
  h.forall_of rfl fun _ hi => List.getD_eq_getElem _ _ hi
theorem Are.snoc (h : Are r l n f) {x : α} (p : r x (f n)) : Are r (l ++ [x]) (n + 1) f :=
  ⟨by simp [h.1], fun i hi => by
    by_cases c : i < l.length
    · rw [List.getElem_append_left c]; exact h.2 i c
    · obtain rfl : i = n := by have := h.1; simp at hi; omega
      simpa [List.getElem_append_right (Nat.le_of_not_lt c)] using p⟩
theorem Are.set (h : Are r l n f) (i : ℕ) {x : α} (p : r x (g i)) (e : ∀ j < n, j ≠ i → f j = g j) : Are r (l.set i x) n g :=
  ⟨by simp [h.1], fun j hj => by
    rw [List.getElem_set]
    split
    · subst ‹i = j›; exact p
    · have : j < l.length := by simpa using hj
      rw [← e j (h.1 ▸ this) (Ne.symm ‹_›)]; exact h.2 j this⟩
theorem Are.replicate {x : α} (p : ∀ i < n, r x (f i)) : Are r (List.replicate n x) n f :=
  ⟨by simp, fun i hi => by simpa using p i (by simpa using hi)⟩
theorem Are.slice (h : Are r l n f) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : Are r (l.slice a b) (b - a) fun i => f (a + i) :=
  ⟨by simp [List.slice, h.1]; omega, fun i hi => by simpa [List.slice] using h.2 (a + i) (by simp [List.slice] at hi; omega)⟩
theorem Are.take (h : Are r l n f) {k : ℕ} (hk : k ≤ n) : Are r (l.take k) k f :=
  ⟨by simp [h.1, hk], fun i hi => by simpa using h.2 i (by simp at hi; omega)⟩
theorem Are.append {l' : List α} {k : ℕ} (h : Are r l n f) (h' : Are r l' k fun i => f (n + i)) : Are r (l ++ l') (n + k) f :=
  ⟨by simp [h.1, h'.1], fun i hi => by
    by_cases c : i < l.length
    · rw [List.getElem_append_left c]; exact h.2 i c
    · have := h'.2 (i - l.length) (by simp at hi; omega)
      rw [List.getElem_append_right (Nat.le_of_not_lt c)]
      beta_reduce at this
      rwa [show n + (i - l.length) = i by have := h.1; omega] at this⟩
theorem Are.setSlice {l' : List α} {k a : ℕ} (h : Are r l n f) (h' : Are r l' k fun i => g (a + i)) (ha : a + k ≤ n)
    (e : ∀ j < n, j < a ∨ a + k ≤ j → f j = g j) : Are r (l.setSlice! a l') n g := by
  have e1 : min l'.length (l.length - a) = l'.length := by have := h.1; have := h'.1; omega
  have := h.1; have := h'.1
  have p : Are r (l.take a ++ l' ++ l.drop (a + k)) (a + k + (n - (a + k))) g :=
    (((h.take (by omega)).congr fun i hi => e i (by omega) (.inl hi)).append h').append
      ⟨by simp; omega, fun i hi => by
        beta_reduce
        rw [← e _ (by simp at hi; omega) (.inr (by omega))]
        simpa using h.2 (a + k + i) (by simp at hi; omega)⟩
  rw [show a + k + (n - (a + k)) = n by omega] at p
  simp only [List.setSlice!, e1, List.take_length]
  rwa [h'.1]

/-! ## Steps -/
theorem Are.index {s : Slice α} (h : Are r s.val n f) {i : Usize} (hi : i.val < n) : Slice.index_usize s i ⦃ x => r x (f i.val) ⦄ :=
  spec_mono (Slice.index_usize_spec s i (by have := h.1; scalar_tac)) fun x e => by rw [e]; exact h.2 _ _
theorem Are.at {v : alloc.vec.Vec α} (h : Are r v.val n f) {i : Usize} (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => r x (f i.val) ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v i (by have := h.1; scalar_tac)) fun x e => by rw [e]; exact h.2 _ _
theorem Are.lend {s : Slice α} (h : Are r s.val n f) {i : Usize} (hi : i.val < n) :
    Slice.index_mut_usize s i ⦃ x back => r x (f i.val) ∧ ∀ y, (back y).val = s.val.set i.val y ⦄ :=
  spec_mono (Slice.index_mut_usize_spec s i (by have := h.1; scalar_tac)) fun x e => by
    obtain ⟨x, b⟩ := x
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h.2 _ _, fun y => by simp⟩
theorem Are.lend_at {v : alloc.vec.Vec α} (h : Are r v.val n f) {i : Usize} (hi : i.val < n) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x back => r x (f i.val) ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  exact spec_mono (alloc.vec.Vec.index_mut_usize_spec v i (by have := h.1; scalar_tac)) fun x e => by
    obtain ⟨x, b⟩ := x
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h.2 _ _, fun y => by simp⟩
theorem Are.push [Fact Words64] {v : alloc.vec.Vec α} (h : Are r v.val n f) {x : α} (p : r x (f n)) (hn : n < 2 ^ 63) :
    alloc.vec.Vec.push v x ⦃ w => Are r w.val (n + 1) f ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec v x (by rw [Calls.wide, h.1]; omega)) fun w e => by rw [e]; exact h.snoc p

end Refine.LargeEngine.Sides
