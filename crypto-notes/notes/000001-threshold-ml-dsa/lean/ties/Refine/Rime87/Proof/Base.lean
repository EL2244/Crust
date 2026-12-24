import Refine.Rime87.Abs
import Rust.Std.Spec
/-! # Small facts on lists, loops and readings, which the proofs of several files use -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime

section Lists
variable {T : Type} [Inhabited T]
theorem get_set (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
theorem ext_get {a b : List T} (hl : a.length = b.length) (h : ∀ j < a.length, a[j]! = b[j]!) : a = b :=
  List.ext_getElem hl fun j h1 h2 => by have := h j h1; rwa [getElem!_pos a j h1, getElem!_pos b j h2] at this
theorem mem_get {l : List T} {x : T} (h : x ∈ l) : ∃ j < l.length, x = l[j]! := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, hj, (getElem!_pos l j hj).symm⟩
theorem get_mem {l : List T} {j : ℕ} (h : j < l.length) : l[j]! ∈ l := by rw [getElem!_pos l j h]; exact List.getElem_mem h
theorem array_index {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem slice_index (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem vec_index (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
/-- A loop that writes place i of a list at turn i, with a value that meets P i, in any holder of lists. -/
theorem fill_list {σ : Type} (v : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (P : ℕ → T → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (hb : b.val ≤ (v s).length)
    (hs : ∀ (i : Usize) it it' (x : σ), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      (v x).length = (v s).length → (∀ j, a.val ≤ j → j < i.val → P j (v x)[j]!) →
      (∀ j, j < a.val ∨ i.val ≤ j → (v x)[j]! = (v s)[j]!) →
      body (it, x) ⦃ r => ∃ y u, P i.val u ∧ v y = (v x).set i.val u ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (v r).length = (v s).length ∧ (∀ j, a.val ≤ j → j < b.val → P j (v r)[j]!) ∧
      ∀ j, j < a.val ∨ b.val ≤ j → (v r)[j]! = (v s)[j]! ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ (v x).length = (v s).length ∧ (∀ j, a.val ≤ j → j < k → P j (v x)[j]!) ∧
    ∀ j, j < a.val ∨ k ≤ j → (v x)[j]! = (v s)[j]!) _ a b s hab ⟨le_rfl, rfl, fun j h h' => by omega, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, hl, h1, h2⟩
    refine spec_mono (hs i it it' x h0 hi e hl h1 h2) ?_
    rintro _ ⟨y, u, hu, hy, rfl⟩
    refine ⟨_, rfl, by omega, by rw [hy, List.length_set, hl], fun j hj hj' => ?_, fun j hj => ?_⟩
    · rw [hy, get_set _ _ _ _ (by omega)]
      split_ifs with c
      exacts [c ▸ hu, h1 j hj (by omega)]
    · rw [hy, get_set _ _ _ _ (by omega), if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨-, hl, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, hl, h1, h2⟩
end Lists

theorem bytes_get (l : List U8) (j : ℕ) : (bytes l)[j]! = byte l[j]! := by
  simp only [bytes, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
end Rime.Mldsa87.MaskedForm.Tie
