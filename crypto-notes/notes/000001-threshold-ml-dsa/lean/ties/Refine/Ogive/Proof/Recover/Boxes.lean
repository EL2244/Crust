import Refine.Ogive.Proof.Recover.Base
import Refine.Ogive.Proof.Bytes
/-! # Boxes and identifiers -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}

theorem close_box_spec (hX : Computes φ) (seed gid) (i : U16) (secret : Slice U8) (h : secret.val.length ≤ cap) :
    load.close_box seed gid i secret ⦃ r => Same r (closeBox φ (bytes seed.val) (bytes gid.val) i.val (bytes secret.val)) ∧
      r.val.length = secret.val.length + 64 ⦄ := by
  have := usize_big
  unfold load.close_box
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (hk_lit hX "mac") fun f h0 => spec_bind (part_spec hX h0 _) fun f h1 => spec_bind (part_spec hX h1 _) fun f h2 =>
    spec_bind (word_spec hX h2 _) fun f h3 => spec_bind (part_spec hX h3 _) fun f h4 => spec_bind (public_spec hX h4 _) fun mac hm => ?_
  refine spec_bind (hk_lit hX "box") fun f g0 => spec_bind (part_spec hX g0 _) fun f g1 => spec_bind (part_spec hX g1 _) fun f g2 =>
    spec_bind (stream_spec hX g2 _) fun w hw => ?_
  have lw : w.val.length = secret.val.length := by simpa using congrArg List.length hw
  refine spec_bind (xor_spec _ _ (by simp [Slice.length, lw])) fun s ⟨ls, hs⟩ => ?_
  have ls : s.val.length = secret.val.length := by simpa [Slice.length, lw] using ls
  refine spec_mono (join_spec _ _ (by simp [Slice.length, ls]; unfold cap at h; omega)) fun r hr => ⟨?_, by simp [hr, ls]⟩
  simp only [Same, hr, bytes_append, deref_val, vec_mk_val, slice_val, to_slice_val, closeBox, HK_eq, bytes_length] at *
  simp only [List.nil_append, List.cons_append] at hm hw
  rw [hs, hw, hm]; simp
theorem open_box_spec (hX : Computes φ) (seed gid) (i : U16) (boxed : Slice U8) (h : 64 ≤ boxed.val.length) :
    load.open_box seed gid i boxed ⦃ r => Gave (fun v b => Same v b ∧ b.length = boxed.val.length - 64) r
      (openBox φ (bytes seed.val) (bytes gid.val) i.val (bytes boxed.val)) ⦄ := by
  unfold load.open_box
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨len, hl⟩
  have hl : len.val = boxed.val.length - 64 := by simpa using hl
  refine spec_bind (hk_lit hX "box") fun f g0 => spec_bind (part_spec hX g0 _) fun f g1 => ?_
  step as ⟨t, ht, lt⟩
  refine spec_bind (part_spec hX g1 _) fun f g2 => spec_bind (stream_spec hX g2 _) fun w hw => ?_
  have lw : w.val.length = len.val := by simpa using congrArg List.length hw
  step as ⟨u, hu, lu⟩
  refine spec_bind (xor_spec _ _ (by simp [Slice.length, lw, lu])) fun s ⟨ls, hs⟩ => ?_
  have ls : s.val.length = len.val := by simpa [Slice.length, lw] using ls
  refine spec_bind (hk_lit hX "mac") fun f h0 => spec_bind (part_spec hX h0 _) fun f h1 => spec_bind (part_spec hX h1 _) fun f h2 =>
    spec_bind (word_spec hX h2 _) fun f h3 => spec_bind (part_spec hX h3 _) fun f h4 => spec_bind (secret_spec hX h4 _) fun mac hm => ?_
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  step as ⟨t', ht', lt'⟩
  refine spec_bind (same_spec _ _) fun b hb => ?_
  simp only [deref_val, vec_mk_val, slice_val, to_slice_val, List.nil_append, List.cons_append] at hm hw hs hb
  have e1 : bytes t.val = (bytes boxed.val).drop ((bytes boxed.val).length - 64) := by rw [ht, bytes_drop, hl, bytes_length]
  have e2 : bytes t'.val = (bytes boxed.val).drop ((bytes boxed.val).length - 64) := by rw [ht', bytes_drop, hl, bytes_length]
  have e3 : bytes u.val = (bytes boxed.val).take ((bytes boxed.val).length - 64) := by
    rw [hu, List.slice, List.drop_zero, bytes_take, hl, bytes_length]; rfl
  rw [e1] at hw
  rw [hw, e3, hl, ← bytes_length boxed.val, ← HK_eq] at hs
  rw [hm, e2, hs, ← HK_eq] at hb
  simp only [openBox]
  split
  · next c => rw [need_pos (by simpa [c] using hb)]; exact (spec_ok _).2 ⟨hs, by rw [← hs, bytes_length, ls, hl]⟩
  · next c => rw [need_neg (by simpa [c] using hb)]; exact (spec_ok _).2 rfl
theorem root_key_spec (hX : Computes φ) {x τ} (h : IsTerms x τ) (root : Slice U8) :
    load.root_key x root ⦃ r => bytes r.val = rootKey φ τ.form (bytes root.val) ⦄ := by
  unfold load.root_key
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "root/key") fun f h0 => spec_bind (part_spec hX h0 _) fun f h1 => spec_mono (secret_spec hX h1 _) fun r e => ?_
  rw [e, h.form]; rfl
theorem key_id_spec (hX : Computes φ) {x τ} (h : IsTerms x τ) (key sid) (i j : U16) (hi : i.val ≤ 16) (hj : j.val ≤ 16) :
    load.key_id x key sid i j ⦃ r => bytes r.val = keyId φ τ.form (bytes key.val) (bytes sid.val) i.val j.val ⦄ := by
  unfold load.key_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "id") fun f h0 => spec_bind (part_spec hX h0 _) fun f h1 => spec_bind (public_spec hX h1 _) fun l hl =>
    spec_bind (pair_number_spec i j hi hj) fun n hn => spec_mono (f_spec hX _ (by decide) _ _ _ _) fun r e => ?_
  rw [e, hl, hn, h.form, keyId, purposes.1, Nat.mul_comm (2 ^ 8), Nat.mul_comm (2 ^ 20), to_slice_val]; rfl
theorem seed_id_spec (hX : Computes φ) {x τ} (h : IsTerms x τ) (seed : Slice U8) (sid) (c : U16) :
    load.seed_id x seed sid c ⦃ r => bytes r.val = seedId φ τ.form (bytes seed.val) (bytes sid.val) c.val ⦄ := by
  unfold load.seed_id
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (h_lit hX _ "piece/key") fun f h0 => spec_bind (part_spec hX h0 _) fun f h1 => spec_bind (part_spec hX h1 _) fun f h2 =>
    spec_bind (word_spec hX h2 _) fun f h3 => spec_bind (secret_spec hX h3 _) fun b hb => ?_
  step as ⟨s, hs, ls⟩
  step as ⟨t, ht⟩
  rw [Array.from_slice_val _ _ (by simp [ht, hs]), ht, hs, bytes_drop, to_slice_val, hb, h.form, to_slice_val]; rfl
end Refine.Ogive
