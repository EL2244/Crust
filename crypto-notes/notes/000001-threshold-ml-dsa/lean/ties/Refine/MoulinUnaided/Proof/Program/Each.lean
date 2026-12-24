import Refine.MoulinUnaided.Proof.Read
/-! # Lists that hold the first values of a function -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset

variable {α β : Type} [Inhabited α] {R : α → β → Prop} {l : List α} {n : ℕ} {x y : ℕ → β}
/-- The list has n entries, and entry i holds x i. -/
def Each (R : α → β → Prop) (l : List α) (n : ℕ) (x : ℕ → β) : Prop := l.length = n ∧ ∀ i < n, R l[i]! (x i)
theorem Each.congr (h : Each R l n x) (e : ∀ i < n, x i = y i) : Each R l n y := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Each.set (h : Each R l n x) {j : ℕ} {a : α} (ha : R a (y j)) (e : ∀ i < n, i ≠ j → x i = y i) : Each R (l.set j a) n y := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  have := h.2 i hi
  rw [getElem!_pos _ _ (h.1 ▸ hi)] at this
  rw [getElem!_pos _ _ (by simpa [h.1] using hi), List.getElem_set]
  split
  · subst_vars; exact ha
  · exact e i hi (by omega) ▸ this
theorem Each.read {s : Slice α} (h : Each R s.val n x) {i : Usize} (hi : i.val < n) : s.index_usize i ⦃ a => R a (x i.val) ⦄ :=
  spec_mono (Slice.index_usize_spec _ _ (hi.trans_eq h.1.symm)) fun a ha => by
    have := h.2 _ hi; rwa [getElem!_pos _ _ (h.1 ▸ hi), ← ha] at this
theorem Each.write {s : Slice α} (h : Each R s.val n x) {j : Usize} (hj : j.val < n) {a : α} (ha : R a (y j.val))
    (e : ∀ i < n, i ≠ j.val → x i = y i) : s.update j a ⦃ r => Each R r.val n y ⦄ :=
  spec_mono (Slice.update_spec _ _ _ (hj.trans_eq h.1.symm)) fun r hr => by rw [hr, Slice.set_val_eq]; exact h.set ha e
theorem Each.slice (h : Each R l n x) {a m : ℕ} (hm : a + m ≤ n) : Each R (List.slice a (a + m) l) m fun i => x (a + i) := by
  refine ⟨by have := h.1; simp only [List.slice, List.length_take, List.length_drop]; omega, fun i hi => ?_⟩
  rw [List.getElem!_slice _ _ _ _ ⟨by have := h.1; omega, by omega⟩]
  exact h.2 _ (by omega)
theorem Each.setSlice (h : Each R l n x) {a m : ℕ} (hm : a + m ≤ n) {s : List α} {z : ℕ → β} (hs : Each R s m z)
    (inside : ∀ i < m, z i = y (a + i)) (outside : ∀ i < n, i < a ∨ a + m ≤ i → x i = y i) : Each R (l.setSlice! a s) n y := by
  refine ⟨by rw [List.length_setSlice!]; exact h.1, fun i hi => ?_⟩
  by_cases c1 : i < a
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, ← outside i hi (.inl c1)]; exact h.2 i hi
  by_cases c2 : i < a + m
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hs.1]; omega, by rw [h.1]; omega⟩,
      show y i = y (a + (i - a)) by congr 1; omega, ← inside _ (by omega)]
    exact hs.2 _ (by omega)
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [hs.1]; omega), ← outside i hi (.inr (by omega))]; exact h.2 i hi
/-- A run of m entries from a on is taken out, and what comes back is written in its place. -/
theorem Each.run {s : Slice α} (h : Each R s.val n x) {a b : Usize} {m : ℕ} (hb : b.val = a.val + m) (hm : a.val + m ≤ n) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩ ⦃ r =>
      Each R r.1.val m (fun i => x (a.val + i)) ∧ ∀ t, (r.2 t).val = s.val.setSlice! a.val t.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s (by scalar_tac)
    (by have := h.1; scalar_tac)) ?_
  rintro ⟨u, back⟩ ⟨h1, -, h3⟩
  exact ⟨by rw [h1]; dsimp only; rw [hb]; exact h.slice hm, fun t => by dsimp only; rw [h3, Slice.setSlice!_val]⟩
theorem Each.below {l : List U64} {x : ℕ → Fp} (h : Each Word l n x) : Below P l fun i : Fin n => x i :=
  Upto.below ⟨h.1, fun i hi => h.2 i hi⟩
theorem Each.of_below {l : List U64} {x : ℕ → Fp} (h : Below P l fun i : Fin n => x i) : Each Word l n x :=
  ⟨h.length, fun i hi => h.at ⟨i, hi⟩⟩
end Refine.MoulinUnaided.Prog
