import Refine.Ogive.Proof.Bytes.Wipe
import Refine.Mldsa.Proof.Keccak
import Refine.Rime.Proof.Sample
/-! # Framed inputs of the hash, F and the streams of a group -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
open Rime (ascii)
open Rime.Encoding (frame)
variable [X : ogive.Ext] {φ : Fns}

/-- f holds the head and the parts so far. -/
def IsFrame (f : frame.Framed) (head : String) (parts : List Bytes) : Prop := Fed f (frame head parts)
theorem flow_eq (fm tag parts) : φ.flow fm tag parts = φ.h (frame (fm.head ++ tag) parts) := rfl
theorem H_eq (fm tag parts n) : φ.H fm tag parts n = read (φ.h (frame (fm.head ++ tag) parts)) 0 n := rfl
theorem HK_eq (tag parts n) : φ.HK tag parts n = read (φ.h (frame ("rime/keygen/" ++ tag) parts)) 0 n := rfl
theorem link_flow_eq (G : Link) (tag parts) :
    G.flow φ tag parts = φ.h (frame (G.form.head ++ tag) ([G.key, G.pid, le 2 G.set] ++ parts)) := rfl
theorem link_H_eq (G : Link) (tag parts n) :
    G.H φ tag parts n = read (φ.h (frame (G.form.head ++ tag) ([G.key, G.pid, le 2 G.set] ++ parts))) 0 n := rfl
@[simp] theorem H_length (fm tag parts n) : (φ.H fm tag parts n).length = n := read_length ..
@[simp] theorem HK_length (tag parts n) : (φ.HK tag parts n).length = n := read_length ..
@[simp] theorem link_H_length (G : Link) (tag parts n) : (G.H φ tag parts n).length = n := read_length ..
theorem F_length (key purpose counter label) {n : ℕ} (h : n ≤ 136) : (φ.F key purpose counter label n).length = n := by
  rw [Fns.F, List.length_take, List.length_ofFn]; omega
@[simp] theorem purposes : frame.ID.val = ID ∧ frame.TAG.val = TAG ∧ frame.PIECE.val = PIECE ∧ frame.POOL.val = POOL ∧
    frame.GATE.val = GATE ∧ frame.SEAL.val = SEAL ∧ frame.LINK.val = LINK := by
  unfold frame.ID frame.TAG frame.PIECE frame.POOL frame.GATE frame.SEAL frame.LINK; decide
/-- The bytes of a slice that is written out in the source. -/
theorem lit_bytes {n : Usize} {l : List U8} {hl} {x : Bytes} (h : bytes l = x) : bytes (Array.make n l hl).to_slice.val = x := by
  rw [← h]; simp
@[step] theorem pair_number_spec (i j : U16) (hi : i.val ≤ 16) (hj : j.val ≤ 16) :
    frame.pair_number i j ⦃ r => r.val = min i.val j.val * 2 ^ 8 + max i.val j.val * 2 ^ 20 ⦄ := by
  unfold frame.pair_number
  step as ⟨a, ha⟩
  replace ha : a.val = min i.val j.val := by rw [ha]; simp
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  replace hc : c.val = max i.val j.val := by rw [hc]; simp
  step as ⟨d, hd⟩
  have eb : b.val = min i.val j.val * 2 ^ 8 := by
    rw [hb, Nat.shiftLeft_eq]; simp only [core.convert.num.FromU32U16.from_val_eq, ha, U32.size_eq]; omega
  have ed : d.val = max i.val j.val * 2 ^ 20 := by
    rw [hd, Nat.shiftLeft_eq]; simp only [core.convert.num.FromU32U16.from_val_eq, hc, U32.size_eq]; omega
  step as ⟨r, hr⟩
  omega

variable (hX : Computes φ) {f : frame.Framed} {head : String} {parts : List Bytes}
include hX
theorem frame_new_spec (a tag : String) (p t : Slice U8) (hp : bytes p.val = ascii a) (ht : bytes t.val = ascii tag)
    (hl : a.length + tag.length ≤ 64) : frame.Framed.new p t ⦃ f => IsFrame f (a ++ tag) [] ⦄ := by
  have len (s : String) : (ascii s).length = s.length := by simp [ascii, String.length_toList]
  have l1 : p.length = a.length := by rw [Slice.length, ← bytes_length, hp, len]
  have l2 : t.length = tag.length := by rw [Slice.length, ← bytes_length, ht, len]
  obtain ⟨f, e, -⟩ := spec_imp_exists (hX.new p t (by omega))
  have := Fed.new p t f (by omega) e
  rw [e, spec_ok, IsFrame, frame]
  rw [hp, ht, l1, l2] at this
  simpa [ascii, String.toList_append, zeros, String.length_append] using this
theorem h_spec (fm : params.Form) (tag : String) (t : Slice U8) (ht : bytes t.val = ascii tag) (hl : tag.length ≤ 52) :
    frame.h fm t ⦃ f => IsFrame f ((form fm).head ++ tag) [] ⦄ := by
  unfold frame.h
  cases fm <;> simp only [bind_tc_ok] <;>
    exact frame_new_spec hX _ tag _ t (lit_bytes (by decide)) ht (Nat.add_le_add (by decide : _ ≤ 12) hl)
theorem hk_spec (tag : String) (t : Slice U8) (ht : bytes t.val = ascii tag) (hl : tag.length ≤ 52) :
    frame.hk t ⦃ f => IsFrame f ("rime/keygen/" ++ tag) [] ⦄ := by
  unfold frame.hk
  simp only [lift, bind_tc_ok]
  exact frame_new_spec hX _ tag _ t (lit_bytes (by decide)) ht (Nat.add_le_add (by decide : _ ≤ 12) hl)
theorem part_spec (hf : IsFrame f head parts) (x : Slice U8) :
    frame.Framed.part f x ⦃ g => IsFrame g head (parts ++ [bytes x.val]) ⦄ := by
  obtain ⟨g, e, -⟩ := spec_imp_exists (hX.part f _ x hf)
  have := Fed.part f _ x g hf e
  rw [e, spec_ok, IsFrame]
  simpa [frame, Rime.Encoding.le64, le, Slice.length] using this
theorem word_spec (hf : IsFrame f head parts) (x : U16) :
    frame.Framed.word f x ⦃ g => IsFrame g head (parts ++ [le 2 x.val]) ⦄ := by
  unfold frame.Framed.word
  simp only [lift, bind_tc_ok]
  refine spec_mono (part_spec hX hf _) fun g hg => ?_
  rwa [to_slice_val, u16_to_le] at hg
theorem open_spec (hf : IsFrame f head parts) : frame.Framed.open f ⦃ s => Gives s (φ.h (frame head parts)) 0 ⦄ := hX.open _ _ hf
theorem public_spec (hf : IsFrame f head parts) (N : Usize) :
    frame.Framed.public N f ⦃ r => bytes r.val = read (φ.h (frame head parts)) 0 N.val ⦄ := by
  unfold frame.Framed.public
  refine spec_bind (open_spec hX hf) fun s hs => ?_
  simp only [lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨h1, h2, -⟩
  refine (spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ (by simpa using h1), h2]; simp
theorem secret_spec (hf : IsFrame f head parts) (N : Usize) :
    frame.Framed.secret N f ⦃ r => bytes r.val = read (φ.h (frame head parts)) 0 N.val ⦄ := by
  unfold frame.Framed.secret
  simp only [wiped_new, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  refine spec_bind (open_spec hX hf) fun s hs => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨h1, h2, -⟩
  refine (spec_ok _).2 ?_
  show bytes ((Array.repeat N 0#u8).from_slice y).val = _
  rw [Array.from_slice_val _ _ (by simpa using h1), h2]; simp
theorem stream_spec (hf : IsFrame f head parts) (n : Usize) :
    frame.Framed.stream f n ⦃ r => bytes r.val = read (φ.h (frame head parts)) 0 n.val ⦄ := by
  unfold frame.Framed.stream
  step as ⟨v, hv, hv'⟩
  simp only [wiped_new, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (open_spec hX hf) fun s hs => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨h1, h2, -⟩
  refine (spec_ok _).2 ?_
  exact h2.trans (by rw [← hv']; rfl)
theorem f_spec (N : Usize) (hN : N.val ≤ 136) (key : Array U8 32#usize) (purpose : U8) (counter : U32) (label : Array U8 64#usize) :
    frame.f N key purpose counter label ⦃ r => bytes r.val = φ.F (bytes key.val) purpose.val counter.val (bytes label.val) N.val ⦄ := by
  unfold frame.f rime.parts.f
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (array_clone _)) fun v ⟨_, hv'⟩ => ?_
  simp only [wiped_new, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  have := counter.hBounds
  have lv : v.slice.val.length = 1 := hv'
  refine spec_bind (Pₘ := fun s : Slice (Array U8 136#usize) => s.val.length = 1 ∧ fixed 136 (s.val[0]!).val =
      φ.rime.F (Rime.Tie.key key) purpose.val counter.val (Rime.Tie.dig label)) ?_ ?_
  · refine spec_bind (Rime.Tie.blocks_of hX.rime key purpose _ _ label (by simp [lv]; scalar_tac) (by simp [lv])) fun w ⟨h1, h2⟩ => ?_
    step as ⟨s, hs⟩
    · simpa using h1.symm
    rw [hs, deref_val]
    exact ⟨by simpa [lv] using h1, by simpa using h2 0 (by simp [lv])⟩
  rintro s ⟨h1, h2⟩
  refine spec_bind (Rime.Tie.vec_index _ 0#usize (by simp [h1])) fun a ha => spec_mono (cut_spec _ _ _ (by simpa using hN)) fun r hr => ?_
  rw [hr, Fns.F, Fns.block, show φ.rime.F (fix 32 (bytes key.val)) purpose.val counter.val (fix 64 (bytes label.val)) = _ from h2.symm, ofFn_fixed _ _ (by simp), ha]
  simp [part]
theorem link_stream_spec {x : link.Link} {G : Link} (h : IsLink x G) (tag : String) (t : Slice U8) (ht : bytes t.val = ascii tag)
    (hl : tag.length ≤ 52) : link.Link.stream x t ⦃ f => IsFrame f (G.form.head ++ tag) [G.key, G.pid, le 2 G.set] ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold link.Link.stream
  refine spec_bind (h_spec hX _ tag t ht hl) fun f hf => ?_
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, lift, bind_tc_ok]
  refine spec_bind (part_spec hX hf _) fun f1 k1 => spec_bind (part_spec hX k1 _) fun f2 k2 => spec_mono (word_spec hX k2 _) fun g hg => ?_
  rw [to_slice_val, to_slice_val, h1, h2, h3, h4] at hg
  exact hg
/-- The same three calls on a tag that is written out in the source. -/
theorem h_lit (fm : params.Form) (tag : String) {n : Usize} {l : List U8} {hl} (ht : bytes l = ascii tag := by decide)
    (h52 : tag.length ≤ 52 := by decide) : frame.h fm (Array.make n l hl).to_slice ⦃ f => IsFrame f ((form fm).head ++ tag) [] ⦄ :=
  h_spec hX fm tag _ (lit_bytes ht) h52
theorem hk_lit (tag : String) {n : Usize} {l : List U8} {hl} (ht : bytes l = ascii tag := by decide)
    (h52 : tag.length ≤ 52 := by decide) : frame.hk (Array.make n l hl).to_slice ⦃ f => IsFrame f ("rime/keygen/" ++ tag) [] ⦄ :=
  hk_spec hX tag _ (lit_bytes ht) h52
theorem stream_lit {x : link.Link} {G : Link} (h : IsLink x G) (tag : String) {n : Usize} {l : List U8} {hl}
    (ht : bytes l = ascii tag := by decide) (h52 : tag.length ≤ 52 := by decide) :
    link.Link.stream x (Array.make n l hl).to_slice ⦃ f => IsFrame f (G.form.head ++ tag) [G.key, G.pid, le 2 G.set] ⦄ :=
  link_stream_spec hX h tag _ (lit_bytes ht) h52
end Refine.Ogive
