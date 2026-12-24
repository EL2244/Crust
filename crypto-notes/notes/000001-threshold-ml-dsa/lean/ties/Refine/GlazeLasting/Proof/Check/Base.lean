import Rust.GlazeLastingSession.Funs
import Refine.GlazeLasting.Statement.Weights
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeProof.Proof.HashSponge
import Refine.GlazeProof.Proof.Runs
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinUnaided.Statement.Forms
/-! # Lists of words modulo P, and the digest cx -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (F cshake label two)
open Glaze.Argument (After labelled_after)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

theorem held_iff {l : List U64} {v : List F} : Holding l v ↔ List.Forall₂ Word l v := by
  unfold Holding nats
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; rfl
theorem held_length {l : List U64} {v : List F} (h : Holding l v) : l.length = v.length := (held_iff.1 h).length_eq
theorem held_get {l : List U64} {v : List F} (h : Holding l v) {i} (hi : i < l.length) : Word l[i] v[i]! := by
  have := held_length h
  rw [getElem!_pos v i (by omega)]; exact List.Forall₂.get (held_iff.1 h) hi (by omega)
theorem held_set {l : List U64} {v : List F} (h : Holding l v) (i) {w a} (hw : Word w a) : Holding (l.set i w) (v.set i a) := by
  unfold Holding nats at *; rw [List.map_set, List.map_set, h, hw]
theorem held_replicate (n) : Holding (List.replicate n moulin_core.field.Fp.ZERO) (List.replicate n (0 : F)) := by
  unfold Holding nats; rw [List.map_replicate, List.map_replicate, MoulinUnaided.fp_zero]
theorem rel_get {α β} {R : α → β → Prop} [Inhabited β] {l v} (h : List.Forall₂ R l v) {i} (hi : i < l.length) : R l[i] v[i]! := by
  have := h.length_eq
  rw [getElem!_pos v i (by omega)]; exact List.Forall₂.get h hi (by omega)
theorem rel_set {α β} {R : α → β → Prop} {l v} (h : List.Forall₂ R l v) (i) {w a} (hw : R w a) : List.Forall₂ R (l.set i w) (v.set i a) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons a b ih => cases i with
    | zero => exact .cons hw b
    | succ i => exact .cons a (ih i)
theorem rel_push {α β} {R : α → β → Prop} {l v} (h : List.Forall₂ R l v) {w a} (hw : R w a) : List.Forall₂ R (l ++ [w]) (v ++ [a]) :=
  List.rel_append h (.cons hw .nil)
theorem range_map_succ {α} (f : ℕ → α) (n) : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
  rw [List.range_succ, List.map_append]; rfl

theorem vec_at {T} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  simpa using e
theorem slice_at {T} (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  exact e
theorem vec_mut {T} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  simpa using e
theorem vec_at' {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val] := by simpa using vec_at v i h
theorem vec_mut' {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  simpa using vec_mut v i h
theorem clone_vec {T} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem to_vec_of {T} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (s : Slice T) : alloc.slice.Slice.to_vec i s = ok ⟨s⟩ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec i s fun x _ => h x)
  exact e
theorem runs_image {α β γ} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Glaze.Runs x s fun r y => R r (g y)) :
    Glaze.Runs x (s.map g) R := by
  cases s <;> exact h
theorem take_succ! {α} [Inhabited α] {l : List α} {i} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [getElem!_pos l i h, List.take_succ_eq_append_getElem h]

theorem le_cast16 (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = two x.val := by
  rw [u16_to_le, two, UScalar.cast_val_eq]
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, UScalarTy.numBits]
  congr 2 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega
theorem le_cast8 (x : Usize) : bytes [UScalar.cast .U8 x] = le 1 x.val := by
  rw [le_succ]; simp only [bytes, List.map, le, List.range_zero, List.cons.injEq, and_true]
  apply Fin.ext; simp [UScalar.cast_val_eq]
theorem le_six (x : U64) : bytes ((core.num.U64.to_le_bytes x).val.take 6) = le 6 x.val := by
  rw [bytes_take, u64_to_le]; simp [le, List.range_succ]
theorem after_string' {l T} (x : mldsa.keccak.Xof) (s : Slice U8) (h : After x l T) (hs : s.val.length < 2 ^ 61) :
    mldsa.keccak.Xof.absorb_string x s ⦃ y => After y l (T ++ Fips204.Keccak.encodeString (bytes s.val)) ⦄ :=
  spec_mono (Mldsa.absorb_string_spec x s h.2 hs) fun _ hy => h.absorb hy
theorem after_digest {l T} (x : mldsa.keccak.Xof) (h : After x l T) :
    mldsa.keccak.Xof.digest64 x ⦃ y => bytes y.val = Mldsa.read (cshake l T) 0 64 ⦄ :=
  spec_mono (Mldsa.digest64_spec x h.2) fun _ hs => by rwa [Mldsa.labelled_eq _ _ h.1] at hs

variable [Ext]
@[step] theorem count_spec (l : Usize) (h : l.val ≤ 5) : check.count l ⦃ r => r.val = l.val + 62 ⦄ := by
  unfold check.count; step*
theorem size_of [Arith.Laws] (l : Usize) (h : l.val ≤ 5) : check.bytes l ⦃ r => r.val = size l.val ⦄ := by
  have : pairs.TAG.val = 32 := by simp [pairs.TAG]
  have := usize_big
  unfold check.bytes size; step*

end Refine.GlazeLasting.Check
