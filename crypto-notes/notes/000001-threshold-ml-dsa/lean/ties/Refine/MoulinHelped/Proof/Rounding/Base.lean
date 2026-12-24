import Refine.MoulinHelped.Core.Proof.Field.Lift
import Refine.MoulinHelped.Core.Proof.Gauss.DrawWord
import Refine.MoulinHelped.Core.Proof.Params.Law
import Refine.MoulinHelped.Proof.Batch.Tools
import Refine.MoulinHelped.Proof.Channel.Base
import Rust.MoulinMajority.Funs.Rounding
open Common
/-! # Rows of values, entry by entry -/
noncomputable section
namespace Refine.Helped.Audit
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
/-! ## Tables -/
section
variable {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f g : ℕ → β}
/-- The list has n entries, and entry i stands for f i. -/
def Tab (R : α → β → Prop) (l : List α) (n : ℕ) (f : ℕ → β) : Prop := l.length = n ∧ ∀ i (h : i < l.length), R l[i] (f i)
theorem Tab.len (h : Tab R l n f) : l.length = n := h.1
theorem Tab.get (h : Tab R l n f) (i : ℕ) (hi : i < l.length) : R l[i] (f i) := h.2 i hi
theorem Tab.nil (f : ℕ → β) : Tab R [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Tab.congr (h : Tab R l n f) (e : ∀ i < n, f i = g i) : Tab R l n g :=
  ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Tab.mono {S : α → β → Prop} (h : Tab R l n f) (e : ∀ x v, R x v → S x v) : Tab S l n f :=
  ⟨h.1, fun i hi => e _ _ (h.2 i hi)⟩
theorem Tab.push (h : Tab R l n f) {x : α} (hx : R x (f n)) : Tab R (l ++ [x]) (n + 1) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · obtain rfl : i = l.length := by simp at hi; omega
    simpa using hx
theorem Tab.append {l' : List α} {m : ℕ} (h : Tab R l n f) (h' : Tab R l' m fun i => f (n + i)) :
    Tab R (l ++ l') (n + m) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp [h'.1], fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · rw [List.getElem_append_right (by omega)]
    have := h'.2 (i - l.length) (by simp at hi; omega)
    simpa only [show l.length + (i - l.length) = i by omega] using this
/-- Entry i is replaced, and all others keep their values. -/
theorem Tab.set (h : Tab R l n f) {i : ℕ} {x : α} (hx : R x (g i)) (e : ∀ j < n, j ≠ i → f j = g j) :
    Tab R (l.set i x) n g := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getElem_set]
  have hj' : j < l.length := by simpa using hj
  split_ifs with c
  · exact c ▸ hx
  · exact e j (h.1 ▸ hj') (Ne.symm c) ▸ h.2 j hj'
theorem Tab.replicate {x : α} (hx : ∀ i < n, R x (f i)) : Tab R (List.replicate n x) n f :=
  ⟨by simp, fun i hi => by simpa using hx i (by simpa using hi)⟩
theorem Tab.take (h : Tab R l n f) {m : ℕ} (hm : m ≤ n) : Tab R (l.take m) m f :=
  ⟨by simp [h.1, hm], fun i hi => by rw [List.getElem_take]; exact h.2 i _⟩
theorem Tab.drop (h : Tab R l n f) (m : ℕ) : Tab R (l.drop m) (n - m) fun i => f (m + i) :=
  ⟨by simp [h.1], fun i hi => by rw [List.getElem_drop]; exact h.2 _ _⟩
theorem Tab.slice (h : Tab R l n f) {a b : ℕ} (hb : b ≤ n) : Tab R (l.slice a b) (b - a) fun i => f (a + i) :=
  (h.drop a).take (by omega)

theorem deref_val (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem Tab.deref {v : alloc.vec.Vec α} (h : Tab R v.val n f) : Tab R (alloc.vec.Vec.deref v).val n f := by rwa [deref_val]
theorem hcast_small (i : Usize) (h : i.val < 2 ^ 63) : (UScalar.hcast .I64 i).val = i.val := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem tab_slice (s : Slice α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) : s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_vec (s : alloc.vec.Vec α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_array {N : Usize} (s : Array α N) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_slice_mut (s : Slice α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    s.index_mut_usize i ⦃ x back => R x (f i.val) ∧ ∀ y, (back y).val = s.val.set i.val y ⦄ := by
  have := h.1; step as ⟨x, back, e, e'⟩; exact ⟨e ▸ h.2 _ _, fun y => by simp [e']⟩
end

/-! ## Values -/
/-- A good value that holds v, in any field and in each of the two. -/
def Is {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (x : F) (v : ZMod m) : Prop := L.good x ∧ L.val x = v
abbrev IsP : field.Fp → Moulin.Fp → Prop := Is fpLaws
abbrev IsQ : field.Fq → Fq → Prop := Is fqLaws
/-- A signed word that holds v. -/
def IsZ (x : I64) (v : ℤ) : Prop := x.val = v

theorem tab_ints {l : List I64} {n f} (h : ints l = (List.range n).map f) : Tab IsZ l n f := by
  have e : l.length = n := by simpa using congrArg List.length h
  refine ⟨e, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [IsZ, ints, List.getElem?_eq_getElem hi, List.getElem?_range (e ▸ hi)] using this
variable {F : Type} {I : field.Scalar F} {h : Bool} {L : Laws I (MoulinHelped.modulus h)} {l : List F} {n : ℕ} {z : MoulinMajority.Vals}
theorem tab_iff : Tab (Is L) l n (fun k => half h (z k)) ↔ HoldsIn L h l n z := by
  rw [holdsIn_iff]
  refine ⟨fun t => ⟨fun a ha => ?_, List.ext_getElem (by simp [t.1]) fun i h1 _ => by simpa using (t.2 i _).2⟩, fun ⟨g, e⟩ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (t.2 i hi).1
  · have len : l.length = n := by simpa using congrArg List.length e
    exact ⟨len, fun i hi => ⟨g _ (List.getElem_mem hi), by simpa [hi, len ▸ hi] using congrArg (·[i]?) e⟩⟩
theorem tab_p {l : List U64} : Tab IsP l n (fun k => (z k).1) ↔ HoldsP l n z := (tab_iff (h := false) (L := fpLaws)).trans holdsIn_p
theorem tab_q {l : List U32} : Tab IsQ l n (fun k => (z k).2) ↔ HoldsQ l n z := (tab_iff (h := true) (L := fqLaws)).trans holdsIn_q
theorem coordinates_val : dist.COORDINATES.val = 2816 := by unfold dist.COORDINATES; rfl
theorem rows_val : rounding.ROWS.val = 40 := by unfold rounding.ROWS; rfl
theorem key_val : committee.KEY.val = 64 := by unfold committee.KEY; rfl
theorem slice_range {T β : Type} {R : T → β → Prop} {f} {s : Slice T} (t : Tab R s.val n f) (a b : Usize) (k : ℕ) (e : b.val = a.val + k) (hb : b.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r => Tab R r.val k fun i => f (a.val + i) ⦄ := by
  have := t.1
  step as ⟨r, er⟩
  have := t.slice (a := a.val) hb
  rwa [← er, show b.val - a.val = k by omega] at this
theorem vec_range' {T β : Type} {R : T → β → Prop} {f} {s : alloc.vec.Vec T} (t : Tab R s.val n f) (a b : Usize) (k : ℕ) (e : b.val = a.val + k) (hb : b.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r => Tab R r.val k fun i => f (a.val + i) ⦄ :=
  spec_mono (vec_range s a b (by omega) (t.1 ▸ hb)) fun r er => by
    have := t.slice (a := a.val) hb
    rwa [← er, show b.val - a.val = k by omega] at this
/-- Block k of w bytes. -/
theorem block_spec (s : Slice U8) (w : ℕ) (k a b : Usize) (ha : a.val = w * k.val) (hb : b.val = w * (k.val + 1)) (hl : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨a, b⟩ ⦃ r =>
      bytes r.val = blockAt w k.val (bytes s.val) ∧ r.val.length = w ⦄ := by
  have : a.val + w = b.val := by rw [ha, hb]; ring
  step as ⟨r, er, lr⟩
  exact ⟨by rw [er, List.slice, bytes_take, bytes_drop, blockAt, ha, show b.val - w * k.val = w by omega], by scalar_tac⟩
end Refine.Helped.Audit
