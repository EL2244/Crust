import Refine.RimeWider.Proof.Keygen.Base
/-! # Parts of slices, comparisons and the operator ? -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
namespace Describing
variable {T : Type}
theorem range_part (s : Slice T) (a b : Usize) {n : ℕ} (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  spec_mono (AllLive.Tie.slice_range s a b (by omega) hb) fun _ e => by rw [e, part, show b.val - a.val = n by omega]
theorem vec_part (v : alloc.vec.Vec T) (a b : Usize) {n : ℕ} (h : b.val = a.val + n) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ y => y.val = part v.val a.val n ⦄ :=
  range_part v.slice a b h hb
theorem range_to (s : Slice T) (b : Usize) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ y => y.val = s.val.take b.val ⦄ := by
  step as ⟨y, hy⟩
  simpa using hy
theorem vec_to (v : alloc.vec.Vec T) (b : Usize) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨b⟩ ⦃ y => y.val = v.val.take b.val ⦄ :=
  range_to v.slice b hb
theorem array_full {N : Usize} (a : Array T N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b =
    ok (!decide (a.val = b.val)) := ne_of_eq _ (slice_eq a b)
theorem bytes_part (l : List U8) (a n : ℕ) : bytes (part l a n) = part (bytes l) a n := by rw [part, part, bytes_take, bytes_drop]
theorem part_length {α : Type} (l : List α) {a n : ℕ} (h : a + n ≤ l.length) : (part l a n).length = n := by
  simp only [part, List.length_take, List.length_drop]; omega
theorem part_take {α : Type} (l : List α) (a : ℕ) {n m : ℕ} (h : m ≤ n) : (part l a n).take m = part l a m := by
  simp only [part, List.take_take, min_eq_left h]
theorem part_drop {α : Type} (l : List α) (a n m : ℕ) : (part l a n).drop m = part l (a + m) (n - m) := by
  simp only [part, List.drop_take, List.drop_drop]
theorem branch_ok {α : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok a : Res α) =
    ok (.Continue a) := rfl
theorem branch_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : Res α) =
    ok (.Break (.Err e)) := rfl
theorem from_err (α : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame]
theorem from16 (j : U16) : (core.convert.num.FromUsizeU16.from j).val = j.val := by simp
theorem cast16 (j : Usize) (h : j.val < 65535) : UScalar.cast .U16 j + 1#u16 ⦃ i => i.val = j.val + 1 ⦄ := AllLive.Tie.cast16 j h
/-- One more turn of a list of tests. -/
theorem forM_succ (f : ℕ → Except Why Unit) (n : ℕ) :
    (List.range' 1 (n + 1)).forM f = (List.range' 1 n).forM f >>= fun _ => f (n + 1) := by
  rw [List.range'_concat]
  simp only [List.forM_eq_forM, List.forM_append, List.forM_cons, List.forM_nil, one_mul, Nat.add_comm 1 n]
  congr 1; funext _; cases f (n + 1) <;> rfl
theorem forM_ok {f : ℕ → Except Why Unit} : ∀ {l : List ℕ}, l.forM f = .ok () → ∀ j ∈ l, f j = .ok ()
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.forM_eq_forM, List.forM_cons] at h
    cases e : f a with
    | error w => rw [e] at h; cases h
    | ok u =>
      rw [e] at h
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      exacts [e, forM_ok (l := l) h j hj]
theorem need_ok {p : Prop} {w : Why} {β : Type} {k : Unit → Except Why β} {b : β} (h : (need p w >>= k) = .ok b) : p ∧ k () = .ok b := by
  by_cases c : p
  · rw [need_bind_pos c] at h; exact ⟨c, h⟩
  · rw [need_bind_neg c] at h; cases h
end Describing
end Refine.RimeWider
