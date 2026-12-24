import Refine.MoulinUnaided.Statement.Core
import Rust.Std.Spec
/-! # The readings at an index, and vectors that a loop fills -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Finset

/-! ## Lists related place by place -/
section Lists
variable {α β : Type} [Inhabited α] {R : α → β → Prop} {n : ℕ} {l : List α} {x : Fin n → β}
/-- The first k places of l are related to those of x, and l has no more. -/
def Upto (R : α → β → Prop) (k : ℕ) (l : List α) (x : Fin n → β) : Prop :=
  l.length = k ∧ ∀ j : Fin n, j.val < k → R l[j.val]! (x j)
theorem Upto.nil : Upto R 0 [] x := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Upto.push {k : ℕ} (h : Upto R k l x) (hk : k < n) {a : α} (ha : R a (x ⟨k, hk⟩)) : Upto R (k + 1) (l ++ [a]) x := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases e : j.val = k
  · have : (l ++ [a])[j.val]! = a := by
      rw [getElem!_pos _ _ (by simp [h.1]; omega), List.getElem_append_right (by rw [h.1]; omega)]; simp
    rw [this, show j = ⟨k, hk⟩ from Fin.ext e]; exact ha
  · have hl : j.val < l.length := by rw [h.1]; omega
    have : (l ++ [a])[j.val]! = l[j.val]! := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left hl, getElem!_pos l j.val hl]
    rw [this]; exact h.2 j (by omega)
theorem Upto.at (h : Upto R n l x) {i : ℕ} (hi : i < n) : R (l[i]'(h.1 ▸ hi)) (x ⟨i, hi⟩) := by
  have := h.2 ⟨i, hi⟩ hi
  rwa [getElem!_pos l i (h.1 ▸ hi)] at this
theorem forall₂_iff : List.Forall₂ R l (List.ofFn x) ↔ Upto R n l x := by
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j _ => by rw [getElem!_pos l j.val (h1 ▸ j.isLt)]; exact h2 j (h1 ▸ j.isLt) j.isLt⟩
  · intro h
    exact ⟨h.1, fun i _ hi => h.at hi⟩
theorem Upto.vec_index {v : alloc.vec.Vec α} (h : Upto R n v.val x) {i : Usize} (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ a => R a (x ⟨i, hi⟩) ⦄ := by
  have := h.1
  step as ⟨a, ha⟩
  rw [ha]; exact h.at hi
theorem Upto.slice_index {s : Slice α} (h : Upto R n s.val x) {i : Usize} (hi : i.val < n) :
    Slice.index_usize s i ⦃ a => R a (x ⟨i, hi⟩) ⦄ := by
  have := h.1
  step as ⟨a, ha⟩
  rw [ha]; exact h.at hi
theorem Upto.array_index {N : Usize} {s : Array α N} (h : Upto R n s.val x) {i : Usize} (hi : i.val < n) :
    Array.index_usize s i ⦃ a => R a (x ⟨i, hi⟩) ⦄ := by
  have := h.1
  step as ⟨a, ha⟩
  rw [ha]; exact h.at hi
end Lists

/-! ## Words -/
section Words
variable {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m}
theorem below_iff : Below m l x ↔ Upto Word n l x := by
  rw [← forall₂_iff, Below, nats, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
    show (List.ofFn fun i => (x i).val) = (List.ofFn x).map ZMod.val by rw [List.map_ofFn]; rfl, List.forall₂_map_right_iff]
  rfl
theorem _root_.Rust.Below.upto (h : Below m l x) : Upto Word n l x := below_iff.1 h
theorem Upto.below (h : Upto Word n l x) : Below m l x := below_iff.2 h
theorem _root_.Rust.Below.at (h : Below m l x) (i : Fin n) : Word l[i.val]! (x i) := h.upto.2 i i.isLt
theorem Word.lt [NeZero m] {w : UScalar ty} {a : ZMod m} (h : Word w a) : w.val < m := h.trans_lt a.val_lt
theorem Word.cast [NeZero m] {w : UScalar ty} {a : ZMod m} (h : Word w a) : (w.val : ZMod m) = a := by
  rw [h, ZMod.natCast_zmod_val]
theorem Word.of_lt {w : UScalar ty} (h : w.val < m) : Word w (w.val : ZMod m) := (ZMod.val_cast_of_lt h).symm
theorem Word.congr {w : UScalar ty} {a b : ZMod m} (h : Word w a) (e : a = b) : Word w b := e ▸ h
theorem _root_.Rust.Below.congr {y : Fin n → ZMod m} (h : Below m l x) (e : x = y) : Below m l y := e ▸ h
end Words
section Ints
variable {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {x : Fin n → ℤ}
theorem intsAre_iff : IntsAre l x ↔ Upto (fun w (a : ℤ) => w.val = a) n l x := by
  rw [← forall₂_iff, IntsAre, ints, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
theorem _root_.Rust.IntsAre.upto (h : IntsAre l x) : Upto (fun w (a : ℤ) => w.val = a) n l x := intsAre_iff.1 h
end Ints

/-! ## Elements -/
section Elements
variable {n : ℕ} {l : List field.F3} {x : Fin n → F} {a : field.F3} {y : F}
theorem elts_iff : Elts l x ↔ Upto Elt n l x := forall₂_iff
theorem Elts.upto (h : Elts l x) : Upto Elt n l x := elts_iff.1 h
theorem Upto.elts (h : Upto Elt n l x) : Elts l x := elts_iff.2 h
theorem Elts.length (h : Elts l x) : l.length = n := h.upto.1
theorem Elts.at (h : Elts l x) (i : Fin n) : Elt l[i.val]! (x i) := h.upto.2 i i.isLt
theorem Elts.congr {z : Fin n → F} (h : Elts l x) (e : x = z) : Elts l z := e ▸ h
theorem Elt.congr {z : F} (h : Elt a y) (e : y = z) : Elt a z := e ▸ h
theorem Elt.at (h : Elt a y) (i : Fin 3) : Word a.val[i.val]! (coords y i) := Below.at h i
/-- Reading coordinate i of an element. -/
theorem Elt.index (h : Elt a y) {i : Usize} (hi : i.val < 3) : Array.index_usize a i ⦃ w => Word w (coords y ⟨i, hi⟩) ⦄ :=
  (Below.upto h).array_index hi
theorem Elt.make {u v w : U64} (h0 : Word u (coords y 0)) (h1 : Word v (coords y 1)) (h2 : Word w (coords y 2)) :
    Elt (Array.make 3#usize [u, v, w]) y := by
  show nats [u, v, w] = _
  simp only [nats, List.map, List.ofFn_succ, List.ofFn_zero]
  rw [h0, h1, h2]; rfl
/-- Any three reduced words are an element. -/
theorem Elt.of_words {u v w : U64} {b c d : Fp} (h0 : Word u b) (h1 : Word v c) (h2 : Word w d) :
    Elt (Array.make 3#usize [u, v, w]) (coords.symm ![b, c, d]) :=
  Elt.make (by simpa using h0) (by simpa using h1) (by simpa using h2)
theorem Elt.unique {z : F} (h : Elt a y) (h' : Elt a z) : y = z := by
  refine coords.injective (funext fun i => ZMod.val_injective _ ?_)
  exact (h.at i).symm.trans (h'.at i)
end Elements

/-! ## Tables -/
section Tables
variable {α : Type} {n w : ℕ}
theorem flat_lt {r k : ℕ} (hr : r < n) (hk : k < w) : r * w + k < n * w :=
  calc r * w + k < r * w + w := by omega
    _ = (r + 1) * w := by ring
    _ ≤ n * w := Nat.mul_le_mul_right w hr
theorem flat_at (f : Fin n → Fin w → α) {r k : ℕ} (hr : r < n) (hk : k < w) (h : r * w + k < n * w) :
    flat f ⟨r * w + k, h⟩ = f ⟨r, hr⟩ ⟨k, hk⟩ := by
  have hw : 0 < w := by omega
  simp only [flat, Fin.divNat, Fin.modNat]
  congr 2
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
end Tables
end Refine.MoulinUnaided
