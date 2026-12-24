import Refine.RangeKeys.Proof.Deal
import Refine.RangeKeys.Proof.Echo
import Refine.RangeKeys.Proof.Decode
import Refine.Nilas.Proof.Replies
import Refine.Nilas.Proof.Certificate
/-! # Reads and writes of slices and vectors, and loops over the parties -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

section
variable {T : Type}
theorem vidx [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val h]
theorem sidx [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val h]
theorem srange (s : Slice T) (a b : Usize) (n : ℕ) (h1 : b.val = a.val + n) (h2 : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r =>
      r.val = cut s.val a.val n ∧ r.val.length = n ⦄ := by
  step as ⟨r, h, _⟩
  rw [h, slice_eq_cut, h1, Nat.add_sub_cancel_left]
  exact ⟨rfl, by simp; omega⟩
theorem sto (s : Slice T) (b : Usize) (h : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ r =>
      r.val = s.val.take b.val ∧ r.val.length = b.val ⦄ := by
  step as ⟨r, h', _⟩
  rw [h', slice_zero]
  exact ⟨rfl, by simp; omega⟩
theorem sfrom (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ r =>
      r.val = s.val.drop a.val ∧ r.val.length = s.val.length - a.val ⦄ := by
  step as ⟨r, h', _⟩
  rw [h']
  exact ⟨rfl, by simp⟩
theorem vrange (s : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h1 : b.val = a.val + n) (h2 : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r =>
      r.val = cut s.val a.val n ∧ r.val.length = n ⦄ := srange s.slice a b n h1 h2
theorem vto (s : alloc.vec.Vec T) (b : Usize) (h : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ r =>
      r.val = s.val.take b.val ∧ r.val.length = b.val ⦄ := sto s.slice b h
theorem vfrom (s : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ r =>
      r.val = s.val.drop a.val ∧ r.val.length = s.val.length - a.val ⦄ := sfrom s.slice a h
theorem vmut [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back =>
      x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos v.val i.val h], fun y => by rw [hb]; simp⟩
theorem vmut' [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨by rw [hx, getElem!_pos v.val i.val h], fun y => by rw [hb]; simp⟩
theorem eq_ok {x : Result T} {y : T} (h : x ⦃ r => r = y ⦄) : x = ok y := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h; exact e
theorem vget [Inhabited T] (v : alloc.vec.Vec T) {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[k]! := hi ▸ eq_ok (vidx v i (hi ▸ h))
theorem sget [Inhabited T] (v : Slice T) {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < v.val.length) :
    Slice.index_usize v i = ok v.val[k]! := hi ▸ eq_ok (sidx v i (hi ▸ h))
theorem vempty (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  refine eq_ok (spec_mono (alloc.vec.Vec.is_empty_spec Global v) fun r hr => ?_)
  rw [Bool.eq_iff_iff]; simp [hr]
theorem vpush (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ∧ r.val.length = v.val.length + 1 ⦄ := by
  step as ⟨r, hr⟩
  exact ⟨hr, by rw [hr, List.length_append, List.length_singleton]⟩
theorem get_last [Inhabited T] (l : List T) (x : T) {i : ℕ} (h : i = l.length) : (l ++ [x])[i]! = x := by
  subst h; simp
theorem vfill (inst : core.clone.Clone T) (x : T) (n : Usize) (h : inst.clone x = ok x) :
    alloc.vec.from_elem inst x n ⦃ r => r.val = List.replicate n.val x ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem zmut (i : zeroize.Zeroize T) (x : zeroize.Zeroizing T) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem zref (i : zeroize.Zeroize T) (x : zeroize.Zeroizing T) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem znew (i : zeroize.Zeroize T) (x : T) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
@[simp] theorem new_val : (alloc.vec.Vec.new T).val = [] := rfl
end
theorem vext (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r =>
      bytes r.val = bytes v.val ++ bytes s.val ∧ r.val.length = v.val.length + s.val.length ⦄ :=
  spec_mono (extend_spec' _ (fun _ => rfl) v s h) fun r hr => by rw [hr]; simp
theorem bytes_zeros (n : Usize) : bytes (Array.repeat n 0#u8).to_slice.val = zeros n.val := by
  simp [to_slice_val, bytes, zeros]
theorem bytes_zeros' (n : Usize) : bytes (Array.repeat n 0#u8).val = zeros n.val := by simp [bytes, zeros]
theorem alen {n : Usize} (a : Std.Array U8 n) : a.to_slice.val.length = n.val := by rw [to_slice_val]; exact a.property
theorem aext {n : Usize} (m : ℕ) (v : alloc.vec.Vec U8) (a : Std.Array U8 n) (h : v.val.length + m ≤ Usize.max)
    (hm : n.val = m := by rfl) : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v a.to_slice ⦃ r =>
      bytes r.val = bytes v.val ++ bytes a.val ∧ r.val.length = v.val.length + m ⦄ := by
  have := vext v a.to_slice (by rw [alen, hm]; exact h)
  rwa [alen, hm, to_slice_val] at this
theorem dext (v u : alloc.vec.Vec U8) (h : v.val.length + u.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v u.deref ⦃ r =>
      bytes r.val = bytes v.val ++ bytes u.val ∧ r.val.length = v.val.length + u.val.length ⦄ := by
  have := vext v u.deref (by rw [deref_val]; exact h)
  rwa [deref_val] at this
theorem alen64 (a : A64) : a.to_slice.val.length = 64 := alen a
theorem uadd (a b : Usize) (h : a.val + b.val ≤ Usize.max) : (a + b : Result Usize) ⦃ r => r.val = a.val + b.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem umul (a b : Usize) (h : a.val * b.val ≤ Usize.max) : (a * b : Result Usize) ⦃ r => r.val = a.val * b.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem less (i : Usize) {k : ℕ} (h : i.val = k + 1) : ∃ j : Usize, (i - 1#usize : Result Usize) = ok j ∧ j.val = k := by
  have : (i - 1#usize : Result Usize) ⦃ r => r.val = k ⦄ := by
    step as ⟨r, hr⟩
    omega
  exact spec_imp_exists this
theorem more (i : Usize) (h : i.val < Usize.max) : ∃ j : Usize, (i + 1#usize : Result Usize) = ok j ∧ j.val = i.val + 1 :=
  spec_imp_exists (uadd i 1#usize (by scalar_tac))
theorem times (c : Usize) (m : ℕ) (i : Usize) (h : m * i.val ≤ Usize.max) (hc : c.val = m := by rfl) :
    ∃ j : Usize, (c * i : Result Usize) = ok j ∧ j.val = m * i.val := by
  subst hc; exact spec_imp_exists (umul c i h)
theorem ne_group (h : GroupIs grp g) (a b : Std.Array U8 96#usize) (hb : bytes b.val = g.mark) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ g.mark)) := by
  rw [array_ne, ← hb]
  congr 1
  simp only [ne_eq, decide_eq_decide, not_iff_not]
  exact ⟨fun e => by rw [e], fun e => Aeneas.Std.Array.ext _ _ (bytes_inj.1 e)⟩

theorem yes {α : Type} {c : Prop} {_ : Decidable c} {t e S : α} (hS : (if c then t else e) = S) (h : c) : S = t := by
  rw [← hS, if_pos h]
theorem no {α : Type} {c : Prop} {_ : Decidable c} {t e S : α} (hS : (if c then t else e) = S) (h : ¬ c) : e = S := by
  rw [← hS, if_neg h]

/-- A loop over the parties 1 to n. I k s holds after the first k parties. -/
theorem party_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (n : ℕ) (e : Usize) (s : σ) (he : e.val = n + 1) (h0 : I 0 s)
    (hs : ∀ (i : Usize) (k : ℕ) it it' s, i.val = k + 1 → k < n → nextOf it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I n s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨1#usize, e⟩, s) ⦃ post ⦄ := by
  refine span_loop stepsSize body (fun k s => I (k - 1) s) post 1#usize e s (by simpa using h0) ?_ ?_
  · intro i it it' s h1 h2 e' h
    have h1' : 1 ≤ i.val := by simpa using h1
    refine spec_mono (hs i (i.val - 1) it it' s (by omega) (by omega) e' h) ?_
    rintro _ ⟨s', rfl, h'⟩
    exact Or.inl ⟨s', rfl, by rwa [show i.val + 1 - 1 = i.val - 1 + 1 by omega]⟩
  · intro it it' s e' h
    exact hd it it' s e' (by rwa [show max (1#usize).val e.val - 1 = n by simp [he]] at h)
theorem upto_succ (k : ℕ) : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
  rw [List.range'_concat]; simp [Nat.add_comm]
theorem one_yes {α : Type} {p : α → Bool} {a : α} (h : p a = true) : List.filter p [a] = [a] := by simp [h]
theorem one_no {α : Type} {p : α → Bool} {a : α} (h : ¬ p a = true) : List.filter p [a] = [] := by simp [h]
theorem mem_upto {n l : ℕ} : l ∈ List.range' 1 n ↔ 1 ≤ l ∧ l ≤ n := by simp [List.mem_range'_1]; omega
theorem upto_get {α : Type} [Inhabited α] (f : ℕ → α) {n l : ℕ} (h1 : 1 ≤ l) (h : l ≤ n) :
    ((List.range' 1 n).map f)[l - 1]! = f l := by
  rw [getElem!_pos _ _ (by simp; omega)]; simp [show 1 + (l - 1) = l by omega]
theorem upto_ext {α : Type} [Inhabited α] {v : List α} {n : ℕ} {f : ℕ → α} (hl : v.length = n)
    (h : ∀ l, 1 ≤ l → l ≤ n → v[l - 1]! = f l) : v = (List.range' 1 n).map f :=
  list_ext! (by simp [hl]) fun i hi => by
    have := h (i + 1) (by omega) (by omega)
    rw [← upto_get f (l := i + 1) (by omega) (by omega : i + 1 ≤ n)] at this
    simpa using this
theorem owned_get (l : List (alloc.vec.Vec U8)) (j : ℕ) : (owned l)[j]! = bytes (l[j]!).val := by
  by_cases h : j < l.length
  · simp [owned, h]
  · simp [owned, h]; rfl
theorem map_set! {α β : Type} (f : α → β) (l : List α) (i : ℕ) (y : α) : (l.set i y).map f = (l.map f).set i (f y) :=
  List.map_set

end Refine.RangeKeys
