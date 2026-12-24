import Refine.Ogive.Proof.Bytes
import Refine.Ogive.Statement.Stage
/-! # Reads and writes at an index, and the numbers of a row -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
omit X
variable {T : Type} [Inhabited T]

theorem vec_at (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val h]
theorem vec_put (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back =>
      x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos v.val i.val h], fun y => by rw [hb]; simp⟩
theorem slice_at (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val h]
theorem array_at {N : Usize} (v : Array T N) (i : Usize) (h : i.val < N.val) : Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  have := v.property
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val (by omega)]
theorem array_put {N : Usize} (v : Array T N) (i : Usize) (x : T) (h : i.val < N.val) :
    Array.update v i x ⦃ w => w.val = v.val.set i.val x ⦄ := by
  have := v.property
  step as ⟨w, hw⟩
  rw [hw]; simp
theorem set_at (l : List T) {i : ℕ} (x : T) (j : ℕ) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases c : j = i
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rw [if_neg c]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem nats_at {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[i]?
  · show 0 = (default : UScalar ty).val
    cases ty <;> simp
  · rfl
/-- A list of words is known by its length and its entries. -/
theorem nats_upTo {ty} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (hl : l.length = n) (h : ∀ i < n, (l[i]!).val = f i) :
    nats l = upTo n f := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  have := h i hi
  rw [getElem!_pos l i (by omega)] at this
  simp [nats, upTo, this]
theorem of_upTo {ty} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : nats l = upTo n f) :
    l.length = n ∧ ∀ i < n, (l[i]!).val = f i :=
  ⟨by simpa using congrArg List.length h, fun i hi => by rw [← nats_at, h, upTo_get f hi]⟩
theorem forall₂_at {α β : Type} [Inhabited α] [Inhabited β] {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    {i : ℕ} (hi : i < b.length) : R a[i]! b[i]! := by
  have l := h.length_eq
  rw [getElem!_pos a i (by omega), getElem!_pos b i hi]
  exact (List.forall₂_iff_get.1 h).2 i (by omega) hi
omit [Inhabited T] in
theorem full_at {N : Usize} (a : Array T N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
omit [Inhabited T] in
theorem full_mut {N : Usize} (a : Array T N) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () =
      ok (a.to_slice, a.from_slice) := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
omit [Inhabited T] in
/-- The entry of a vector that stands for a list. -/
theorem vec_rel {β : Type} [Inhabited β] {R : T → β → Prop} {v : alloc.vec.Vec T} {l : List β} (h : List.Forall₂ R v.val l) (i : Usize)
    {n : ℕ} (hi : i.val = n) (hn : n < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => R x l[n]! ⦄ := by
  subst hi
  have e := h.length_eq
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos l i.val hn]
  exact (List.forall₂_iff_get.1 h).2 i.val (by omega) hn
theorem size_mul (a b : Usize) (h : a.val * b.val < 2 ^ 31) : (a * b : Result Usize) ⦃ r => r.val = a.val * b.val ⦄ := by
  have := usize_big
  step as ⟨r, hr⟩
  exact hr
theorem size_add (a b : Usize) (h : a.val + b.val < 2 ^ 31) : (a + b : Result Usize) ⦃ r => r.val = a.val + b.val ⦄ := by
  have := usize_big
  step as ⟨r, hr⟩
  exact hr
theorem size_sub (a b : Usize) (h : b.val ≤ a.val) : (a - b : Result Usize) ⦃ r => r.val = a.val - b.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem size_mod (a b : Usize) (h : 0 < b.val) : (a % b : Result Usize) ⦃ r => r.val = a.val % b.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem word_cast (x : Usize) (h : x.val < 2 ^ 16) : (UScalar.cast .U16 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem one_shl (step : I32) {k : ℕ} (hk : step.val = k) (h : k ≤ 7) : (1#usize <<< step : Result Usize) ⦃ b => b.val = 2 ^ k ⦄ := by
  have pk : 2 ^ k ≤ 128 := Nat.pow_le_pow_right (by decide) h
  step as ⟨b, hb, hb'⟩
  · rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  rw [hb, hk]; simp only [Int.toNat_natCast, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by have := usize_big; have := Usize.size_def; scalar_tac)
/-- The numbers that the rows of three signers give to a stage. -/
theorem circle_of {ρ : Row} (h : ρ ∈ rows) (hn : ρ.n ≠ 0) : (ρ.bits = 6 ∨ ρ.bits = 7) ∧ ρ.lo ≤ 32 :=
  (by decide : ∀ ρ ∈ rows, ρ.n ≠ 0 → (ρ.bits = 6 ∨ ρ.bits = 7) ∧ ρ.lo ≤ 32) ρ h hn
theorem three_row {τ : Terms} (h : τ.Fit) (hf : τ.form = .three) : τ.row.n ≠ 0 := by
  have := h.2
  rw [if_pos hf] at this
  exact this.1
end Refine.Ogive
