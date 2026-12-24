import Refine.Ogive.Proof.Bytes.Wipe
/-! # Ranges of slices, related lists and steps over lists -/
noncomputable section
namespace Refine.Ogive.Tools
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable {T α β : Type}

/-! ## Ranges -/
theorem range_spec (s : Slice T) (i j : Usize) (h : i.val ≤ j.val) (h' : j.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨i, j⟩ ⦃ r => r.val = part s.val i.val (j.val - i.val) ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, slice_part]
theorem vec_range_spec (v : alloc.vec.Vec T) (i j : Usize) (h : i.val ≤ j.val) (h' : j.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨i, j⟩ ⦃ r => r.val = part v.val i.val (j.val - i.val) ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, slice_part]
/-- A part of a written string that lies in what was written, and the whole string. -/
theorem set_all (l x : List T) (h : x.length = l.length) : l.setSlice! 0 x = x := by
  simp [List.setSlice!, h]
theorem set_part (l x : List T) (a : ℕ) (h : a + x.length ≤ l.length) :
    l.setSlice! a x = l.take a ++ x ++ l.drop (a + x.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le le_rfl]

/-! ## Related lists -/
variable {R : α → β → Prop} {u : List α} {v : List β}
theorem rel_get [Inhabited α] [Inhabited β] (h : List.Forall₂ R u v) {i : ℕ} (hi : i < v.length) : R u[i]! v[i]! := by
  have l := h.length_eq
  rw [getElem!_pos u i (by omega), getElem!_pos v i hi]
  exact h.get _ _
theorem rel_get' (h : List.Forall₂ R u v) {i : ℕ} (hu : i < u.length) (hv : i < v.length) : R u[i] v[i] := h.get _ _
theorem rel_snoc (h : List.Forall₂ R u v) {a b} (k : R a b) : List.Forall₂ R (u ++ [a]) (v ++ [b]) :=
  List.rel_append h (.cons k .nil)
theorem rel_set (h : List.Forall₂ R u v) (i : ℕ) {a b} (k : R a b) : List.Forall₂ R (u.set i a) (v.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i with
    | zero => exact .cons k t
    | succ i => exact .cons h (ih i)
theorem rel_erase (h : List.Forall₂ R u v) (i : ℕ) : List.Forall₂ R (u.eraseIdx i) (v.eraseIdx i) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i with
    | zero => exact t
    | succ i => exact .cons h (ih i)
theorem rel_of_get [Inhabited α] [Inhabited β] (hl : u.length = v.length) (h : ∀ i < v.length, R u[i]! v[i]!) : List.Forall₂ R u v :=
  List.forall₂_of_length_eq_of_get hl fun i h1 h2 => by
    have := h i h2
    rwa [getElem!_pos u i h1, getElem!_pos v i h2] at this
theorem rel_filter (h : List.Forall₂ R u v) (p : α → Bool) (q : β → Bool) (k : ∀ a b, R a b → p a = q b) :
    List.Forall₂ R (u.filter p) (v.filter q) := by
  induction h with
  | nil => exact .nil
  | cons h t ih => rw [List.filter_cons, List.filter_cons, k _ _ h]; split; exacts [.cons h ih, ih]
/-- The entry that takeOut gives stands at the first place with the property. -/
theorem takeOut_at (l : List α) (p : α → Prop) {i : ℕ} (hi : i < l.length) (h : p l[i]) (first : ∀ j (hj : j < i), ¬ p l[j]) :
    takeOut l p = some (l[i], l.eraseIdx i) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih => cases i with
    | zero => have : p a := h; simp [takeOut, this]
    | succ i =>
      have na : ¬ p a := first 0 (by omega)
      have := ih (i := i) (by simpa using hi) h fun j hj => first (j + 1) (by omega)
      simp only [takeOut, Option.map_eq_some_iff, Prod.mk.injEq] at this
      obtain ⟨x, e1, e2, e3⟩ := this
      simp [takeOut, na, e1, e2, e3]
theorem takeOut_none (l : List α) (p : α → Prop) (h : ∀ x ∈ l, ¬ p x) : takeOut l p = none := by
  simpa [takeOut] using h

/-! ## Steps over the numbers below n -/
theorem mapM_succ {m : Type → Type} [Monad m] [LawfulMonad m] (f : ℕ → m α) (n : ℕ) :
    (List.range (n + 1)).mapM f = (do let l ← (List.range n).mapM f; let x ← f n; pure (l ++ [x])) := by
  simp [List.range_succ, List.mapM_append]
theorem mapM_some (f : ℕ → Option α) (g : ℕ → α) (n : ℕ) (h : ∀ i < n, f i = some (g i)) : (List.range n).mapM f = some (upTo n g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mapM_succ, ih fun i hi => h i (by omega), h n (by omega), upTo_succ]; rfl
theorem mapM_none (f : ℕ → Option α) {n i : ℕ} (hi : i < n) (h : f i = none) : (List.range n).mapM f = none := by
  induction n with
  | zero => cases hi
  | succ n ih =>
    rw [mapM_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
    · rw [ih k]; rfl
    · rw [h]; cases (List.range i).mapM f <;> rfl
theorem mapM_ok (f : ℕ → Step α) (g : ℕ → α) (n : ℕ) (h : ∀ i < n, f i = .ok (g i)) : (List.range n).mapM f = .ok (upTo n g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mapM_succ, ih fun i hi => h i (by omega), h n (by omega), upTo_succ]; rfl
/-- The first step that refuses gives the refusal. -/
theorem mapM_error (f : ℕ → Step α) {n i : ℕ} {w} {l} (hi : i < n) (before : (List.range i).mapM f = .ok l) (h : f i = .error w) :
    (List.range n).mapM f = .error w := by
  induction n with
  | zero => cases hi
  | succ n ih =>
    rw [mapM_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
    · rw [ih k]; rfl
    · rw [before, h]; rfl
theorem blame_ok (l : List ℕ) (p : ℕ → Prop) (h : ∀ j ∈ l, p j) : blame l p = .ok () := by
  rw [blame, List.find?_eq_none.2 fun j hj => by simpa using h j hj]
theorem blame_at (l : List ℕ) (p : ℕ → Prop) {i : ℕ} (hi : i < l.length) (h : ¬ p l[i]) (before : ∀ j (hj : j < i), p l[j]) :
    blame l p = .error (.party l[i]) := by
  rw [blame, List.find?_eq_some_iff_getElem.2 ⟨by simpa using h, i, hi, rfl, fun j hj => by simpa using before j hj⟩]
end Refine.Ogive.Tools
