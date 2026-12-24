import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinHelped.Core.Proof.Field.Wide
import Refine.MoulinHelped.Core.Statement.Readings.Held
import Shared.Gauss.Hints.HintRing
open Common Moulin MoulinMajority
/-! # Lists of words read as values, entry by entry -/
noncomputable section
namespace Refine.Helped
open Rust hiding le slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core

/-- The list has n words, and word i is the residue of f i mod P. -/
def Wp (l : List U64) (n : ℕ) (f : ℕ → Fp) : Prop := l.length = n ∧ ∀ i (h : i < l.length), FpOk l[i] ∧ fpOf l[i] = f i
/-- The same mod q. -/
def Wq (l : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := l.length = n ∧ ∀ i (h : i < l.length), FqOk l[i] ∧ fqOf l[i] = f i
section
variable {l : List U64} {n : ℕ} {f g : ℕ → Fp}
theorem Wp.congr (h : Wp l n f) (e : ∀ i < n, f i = g i) : Wp l n g := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Wp.goods (h : Wp l n f) : ∀ x ∈ l, fpLaws.good x := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h.2 i hi).1
theorem Wp.take (h : Wp l n f) {a b : ℕ} (hb : a + b ≤ n) : Wp ((l.drop a).take b) b fun i => f (a + i) :=
  ⟨by simp [h.1]; omega, fun i hi => by simp only [List.getElem_take, List.getElem_drop]; exact h.2 _ _⟩
theorem Wp.map (h : Wp l n f) : l.map fpLaws.val = (List.range n).map f :=
  List.ext_getElem (by simp [h.1]) fun i h1 h2 => by simpa using (h.2 i (by simpa using h1)).2
theorem wp_of_holdsP {z : Vals} (h : HoldsP l n z) : Wp l n fun i => (z i).1 := by
  have ln : l.length = n := by simpa [nats] using congrArg List.length h
  refine ⟨ln, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (ln ▸ hi), Option.map_some, Option.some.injEq] at this
  exact ⟨by show _ < _; rw [this]; exact ZMod.val_lt _, by show ((l[i].val : ℕ) : Fp) = _; rw [this, ZMod.natCast_zmod_val]⟩
/-- A word of the list. -/
theorem Wp.index_spec (h : Wp l n f) (s : Slice U64) (e : s.val = l) (i : Usize) (hi : i.val < n) :
    Slice.index_usize s i ⦃ x => FpOk x ∧ fpOf x = f i.val ⦄ := by
  have : i.val < s.val.length := by rw [e, h.1]; exact hi
  step as ⟨x, ex⟩
  subst e; rw [ex]; exact h.2 _ _
theorem Wp.slice_spec (h : Wp l n f) (s : Slice U64) (e : s.val = l) (a b : Usize) (k : ℕ) (ek : b.val = a.val + k) (hb : b.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) s ⟨a, b⟩ ⦃ r => Wp r.val k fun i => f (a.val + i) ⦄ := by
  have := h.1
  step as ⟨r, er⟩
  subst e
  rw [er, List.slice, show b.val - a.val = k by omega]
  exact h.take (by omega)
theorem Wp.vec_spec {v : alloc.vec.Vec U64} (h : Wp v.val n f) (a b : Usize) (k : ℕ) (ek : b.val = a.val + k) (hb : b.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) v ⟨a, b⟩ ⦃ r => Wp r.val k fun i => f (a.val + i) ⦄ := by
  have := h.1
  step as ⟨r, er⟩
  rw [er, List.slice, show b.val - a.val = k by omega]; exact h.take (by omega)
/-- The sum of products of two lists of words. -/
theorem Wp.dot_spec (h : Wp l n f) {l' : List U64} {n' : ℕ} (h' : Wp l' n' g) (s s' : Slice U64) (e : s.val = l) (e' : s'.val = l')
    (hn : n < 2 ^ 32) (hn' : n ≤ n') : field.Fp.dot s s' ⦃ r => FpOk r ∧ fpOf r = ∑ i ∈ range n, f i * g i ⦄ := by
  subst e e'
  refine spec_mono (fpLaws.dot s s' h.goods h'.goods (by rw [h.1, h'.1, min_eq_left hn']; exact hn)) fun r ⟨gr, er⟩ => ⟨gr, ?_⟩
  show fpLaws.val r = _
  rw [er, dotOf, h.map, h'.map, h.1, h'.1, min_eq_left hn']
  exact sum_congr rfl fun i hi => by
    have : i < n := by simpa using hi
    simp [List.getElem?_range this, List.getElem?_range (show i < n' by omega)]
end
section
variable {l : List U32} {n : ℕ} {f g : ℕ → Fq}
theorem Wq.goods (h : Wq l n f) : ∀ x ∈ l, fqLaws.good x := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h.2 i hi).1
theorem Wq.take (h : Wq l n f) {a b : ℕ} (hb : a + b ≤ n) : Wq ((l.drop a).take b) b fun i => f (a + i) :=
  ⟨by simp [h.1]; omega, fun i hi => by simp only [List.getElem_take, List.getElem_drop]; exact h.2 _ _⟩
theorem wq_of_holdsQ {z : Vals} (h : HoldsQ l n z) : Wq l n fun i => (z i).2 := by
  have ln : l.length = n := by simpa [nats] using congrArg List.length h
  refine ⟨ln, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range (ln ▸ hi), Option.map_some, Option.some.injEq] at this
  exact ⟨by show _ < _; rw [this]; exact ZMod.val_lt _, by show ((l[i].val : ℕ) : Fq) = _; rw [this, ZMod.natCast_zmod_val]⟩
theorem holdsQ_of_wq {z : Vals} (h : Wq l n fun i => (z i).2) : HoldsQ l n z :=
  List.ext_getElem (by simp [nats, h.1]) fun i h1 h2 => by
    have hi : i < l.length := by simpa [nats] using h1
    obtain ⟨a, b⟩ := h.2 i hi
    simp only [nats, List.getElem_map, List.getElem_range]
    rw [show (z i).2 = fqOf l[i] from b.symm, fqOf, ZMod.val_natCast, Nat.mod_eq_of_lt a]
end
end Refine.Helped
