import Refine.LargeEngine.Statement.Setup
import Refine.LargeEngine.Proof.Keys.Base
/-! # Strings, parts and stored keys in the set-ups -/
noncomputable section
namespace Refine.LargeEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs
set_option linter.unusedSimpArgs false

abbrev Messages := Slice (alloc.vec.Vec U8)
theorem vec_ne (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = .ok (decide (a.val ≠ b.val)) := by
  have key : ∀ u v : List U8, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU8.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact key _ _ ‹_›
  · have : a.val ≠ b.val := fun h => ‹¬ _› (congrArg List.length h)
    simp [this]
theorem slice_ne {N : Usize} (t : Slice U8) (a : Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 t a = ok (decide (t.val ≠ a.val)) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.sameList
  rw [core.cmp.listEq_lawful _ fun _ _ => by simp]
  by_cases d : t.val = a.val <;> simp [d, Functor.map]
theorem owned_length (m : List (alloc.vec.Vec U8)) : (owned m).length = m.length := by simp [owned]
theorem owned_get (m : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < m.length) : (owned m)[j]! = bytes (m[j]).val := by
  rw [getElem!_pos _ _ (by simpa [owned] using h)]; simp [owned]
theorem owned_set {v : alloc.vec.Vec (alloc.vec.Vec U8)} {n : ℕ} {f : ℕ → Bytes} (e : owned v.val = (List.range n).map f)
    (l : Usize) (a : alloc.vec.Vec U8) : owned (v.set l a).val = (List.range n).map (Function.update f l.val (bytes a.val)) := by
  have : owned (v.set l a).val = (owned v.val).set l.val (bytes a.val) := by simp [owned, List.map_set]
  rw [this, e]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_set, Function.update_apply, eq_comm]
theorem owned_at {v : List (alloc.vec.Vec U8)} {n : ℕ} {f : ℕ → Bytes} (e : owned v = (List.range n).map f) {i : ℕ} (h : i < v.length) :
    bytes v[i].val = f i := by
  have l : v.length = n := by simpa [owned] using congrArg List.length e
  have := congrArg (·[i]?) e
  simpa [owned, h, l ▸ h] using this
theorem strings_spec (v : alloc.vec.Vec U8) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v n ⦃ r => r.val = List.replicate n.val v ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ v n (vec_clone v)) fun _ h => h.1
theorem full_index_mut {N : Usize} (a : Array U8 N) : core.array.Array.index_mut
    (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok (a.to_slice, a.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem bytes_slice (a b : ℕ) (l : List U8) : bytes (l.slice a b) = ((bytes l).drop a).take (b - a) := by
  rw [List.slice, bytes_take, bytes_drop]
theorem each_zero : ∀ l : List U8, zeroize.each (zeroize.Zeroize.Blanket.zeroize large_engine.U8.Insts.ZeroizeDefaultIsZeroes) l =
    ok ⟨List.replicate l.length 0#u8, by simp⟩
  | [] => rfl
  | x :: l => by
    rw [zeroize.each, each_zero l]
    simp [zeroize.Zeroize.Blanket.zeroize, List.replicate_succ]
    rfl
theorem wipe (z : zeroize.Zeroizing (Array U8 64#usize)) : zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
    (large_engine.Array.Insts.ZeroizeZeroize 64#usize (large_engine.zeroize.Zeroize.Blanket large_engine.U8.Insts.ZeroizeDefaultIsZeroes)) z
    ⦃ r => bytes r.val.val = zeros 64 ⦄ := by
  simp [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, Array.Insts.ZeroizeZeroize.zeroize, each_zero, bytes, zeros]
  rfl
theorem two_cast (a b : Usize) : bytes [UScalar.cast .U8 a, UScalar.cast .U8 b] = two a.val b.val := by
  rw [two, ← byte_cast, ← byte_cast]; rfl
theorem flag_val (a b : Usize) : (UScalar.cast_fromBool .Usize (decide (a > b))).val = if b.val < a.val then 1 else 0 := by
  by_cases c : b.val < a.val <;> simp [c]

/-! ## Parts -/
variable {n j l : ℕ} {len : ℕ → ℕ}
@[simp] theorem total_zero (j : ℕ) (len : ℕ → ℕ) : total 0 j len = 0 := rfl
theorem total_succ (n j : ℕ) (len : ℕ → ℕ) : total (n + 1) j len = total n j len + if n = j then 0 else len n := by
  rw [total, others_succ]; split_ifs <;> simp [total]
theorem total_mono {a b : ℕ} (h : a ≤ b) : total a j len ≤ total b j len := by
  induction h with
  | refl => rfl
  | step _ ih => rw [total_succ]; omega
theorem total_part (hl : l < n) (ne : l ≠ j) : total l j len + len l ≤ total n j len := by
  have := total_mono (j := j) (len := len) (Nat.succ_le_of_lt hl)
  rwa [total_succ, if_neg ne] at this
theorem total_le {c : ℕ} (h : ∀ l, len l ≤ c) : total n j len ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih => have := h n; rw [total_succ, Nat.succ_mul]; split <;> omega
theorem flatMap_others (n v : ℕ) {f g : ℕ → Bytes} (h0 : f v = []) (h : ∀ j < n, j ≠ v → f j = g j) :
    (List.range n).flatMap f = (others n v).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, others_succ, List.flatMap_append, List.flatMap_append, ih fun j hj => h j (by omega)]
    split
    · rename_i c; simp [c, h0]
    · rename_i c; simp [h n (by omega) c]
theorem flat_piece {α : Type} (g : α → Bytes) (k : ℕ) (l : List α) (h : ∀ a ∈ l, (g a).length = k) (i : ℕ) (hi : i < l.length) :
    ((l.flatMap g).drop (k * i)).take k = g l[i] := by
  have e := flat_length (f := g) (n := k) (l := l.take i) fun a ha => h a (List.mem_of_mem_take ha)
  rw [List.length_take, min_eq_left hi.le] at e
  conv_lhs => rw [← List.take_append_drop i l, List.flatMap_append, ← e, List.drop_left, List.drop_eq_getElem_cons hi, List.flatMap_cons]
  exact List.take_left' (h _ (List.getElem_mem _))
theorem flat_range (m : List Bytes) : ((List.range m.length).flatMap fun j => m[j]!) = m.flatten := by
  rw [List.flatMap_def]; congr 1
  exact List.ext_getElem (by simp) fun i a b => by simp [b]

/-! ## Stored keys -/
theorem keys_count {v : alloc.vec.Vec (Array U8 32#usize)} {f : ℕ → Bytes} (e : keyList v = (List.range n).map f) : v.val.length = n := by
  simpa [keyList] using congrArg List.length e
theorem key_at {v : alloc.vec.Vec (Array U8 32#usize)} {f : ℕ → Bytes} (e : keyList v = (List.range n).map f) (hl : l < v.val.length) :
    bytes (v.val[l]).val = f l := by
  have := congrArg (·[l]?) e
  simpa [keyList, hl, keys_count e ▸ hl] using this
theorem _root_.Refine.LargeEngine.Stores.count {k : Keys} {x : Ring3} (H : Stores k x) :
    k.terms.n.val = x.n ∧ k.me.val = x.me ∧ x.me < x.n ∧ 3 ≤ x.n ∧ x.n ≤ 254 ∧ k.pairs.val.length = x.n := by
  have := H.fit.1.terms.small; have := H.fit.1.me; have := H.fit.1.pairs; have a := H.names.1; have := H.names.2.1
  unfold Ring3.n; rw [← a]; omega
/-- What a step of the code gives, before the count of rounds moves. -/
def Gave {S X : Type} (Is : S → X → Prop) (r : core.result.Result (alloc.vec.Vec U8) Abort) (s : S) : Except Abort (X × Bytes) → Prop
  | .ok x => ∃ m, r = .Ok m ∧ Is s x.1 ∧ bytes m.val = x.2
  | .error e => r = .Err e

end Refine.LargeEngine.Proof.Setup
