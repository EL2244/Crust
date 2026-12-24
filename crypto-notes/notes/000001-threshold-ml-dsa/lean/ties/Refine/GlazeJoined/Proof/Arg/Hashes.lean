import Refine.GlazeJoined.Proof.Sizes
import Refine.GlazeJoined.Proof.Arg.Bounds
import Refine.GlazeProof.Proof.HashDraws
/-! # The hashes of an argument -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (labelled_after after_string after_absorb after_elements after_finish strings_two context_spec new_spec' start_spec head_of le4
  sample_rows_runs tag_stream tag_fps tag_number)
attribute [local irreducible] Glaze.Runs

theorem short_length (H n l x) : (short H n l x).length = n := Glaze.Argument.read_length ..
theorem Padded.used {d : Digest} {x : Bytes} (h : Padded d x) : used x.length d = x := by rw [Glaze.Argument.used, h, List.take_left' rfl]
theorem Padded.used' {d : Digest} {x : Bytes} {n} (h : Padded d x ∧ x.length = n) : Glaze.Argument.used n d = x := h.2 ▸ h.1.used
/-- The digest of a sponge that has taken the label l and the bytes T. -/
theorem end_short {l T} (h : glaze_proof.hash.Hasher) (x : mldsa.keccak.Xof) (n : ℕ) (hx : After x l T) (ho : h.out.val = n) (hn : n ≤ 64) :
    h.end x ⦃ d => Padded d (short cshake n l T) ⦄ :=
  spec_mono (Glaze.Argument.end_spec h x ⟨0, n, 0, 0, 0, 0, 0⟩ hx ho hn) fun d hd => by rw [Padded, short_length]; exact hd
theorem coins_spec (c : Slice U8) (hc : c.length ≤ 136) (seed : Std.Array U8 32#usize) :
    argument.coins c seed ⦃ s => Gives s (coins cshake (bytes c.val) (bytes seed.val)) 0 ⦄ := by
  unfold argument.coins
  step as ⟨s, hs⟩
  step with labelled_after s "glaze-joined/block-coins" (by rw [hs]; decide) (by decide) (by rw [hs]; simp) as ⟨x, hx⟩
  step with after_string x c hx (by omega) as ⟨x1, t1⟩
  step as ⟨s1, h1⟩
  step with after_string x1 s1 t1 (by rw [h1]; simp) as ⟨x2, t2⟩
  rw [h1, to_slice_val, List.nil_append, ← strings_two] at t2
  exact after_finish x2 t2
theorem block_digest_spec {p S} (f : Fine S) (h : SizesAre p S) (c : Slice U8) (hc : c.length ≤ 136) (root : Digest) (x : Bytes)
    (hr : Padded root x ∧ x.length = S.hash) (test : Slice Fp) (V : List F) (hv : Holds test.val V) :
    argument.digest p c root test ⦃ d => Padded d (blockDigest cshake S (bytes c.val) x V) ⦄ := by
  unfold argument.digest
  have := f.bounds.hash
  have := h.hash
  step as ⟨s, hs⟩
  step with context_spec s c "glaze-joined/block-digest" p.digest (by rw [hs]; decide) (by decide) (by rw [hs]; simp) (by omega) as ⟨k, k1, k2⟩
  step with start_spec k as ⟨y, hy⟩
  step as ⟨s1, e, _⟩
  step with after_absorb y s1 (hy ▸ k1) as ⟨x2, t2⟩
  step with after_elements x2 test V t2 hv as ⟨x3, t3⟩
  rw [head_of e, h.hash, Padded.used' hr] at t3
  exact end_short k x3 _ t3 (k2 ▸ h.hash) (by omega)
theorem tree_name_spec (c : Slice U8) (hc : c.length ≤ 136) :
    tree.name c ⦃ a => bytes a.val = le 1 (bytes c.val).length ++ bytes c.val ++ zeros (136 - (bytes c.val).length) ⦄ := by
  unfold tree.name
  have big := usize_big
  have hc' : c.val.length ≤ 136 := hc
  step as ⟨i1, h1⟩
  step as ⟨o, ho⟩
  step as ⟨i3, h3⟩
  have v3 : i3.val = 1 + c.val.length := by simpa using h3
  step as ⟨s, back, e1, e2, e3⟩
  have : s.length = c.length := by rw [e2, v3]; simp
  step as ⟨s1, hs1⟩
  have v1 : i1.val = c.val.length := by rw [h1, UScalar.cast_val_eq]; simp; omega
  rw [e3, hs1, ho, bytes_length, ← v1, le_one, v1]
  simp only [Array.set_val_eq, Array.repeat_val]
  rw [show List.replicate (137#usize).val 0#u8 = 0#u8 :: List.replicate 136 0#u8 from rfl]
  generalize 136 = m at hc' ⊢
  simp [List.setSlice!, bytes, zeros, Nat.min_eq_left hc', Nat.add_comm 1]
  exact .inr rfl
theorem hashers_spec {p S} (f : Fine S) (h : SizesAre p S) (c : Slice U8) (hc : c.length ≤ 136) :
    tree.hashers p c ⦃ r => HashersIs r S (bytes c.val) ⦄ := by
  unfold tree.hashers
  step with tree_name_spec c hc as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step with context_spec tree.LEAF s "glaze-joined/tree-leaf" p.digest (by unfold tree.LEAF; decide) (by decide) (by simp [tree.LEAF])
    (by rw [hs]; simp) as ⟨y, hy, hy'⟩
  step with new_spec' tree.NODE "glaze-joined/tree-node" p.digest (by unfold tree.NODE; decide) (by decide) (by simp [tree.NODE]) as ⟨k, k1, k2⟩
  rw [hs, to_slice_val, ha] at hy
  exact ⟨hy, k1, ⟨hy' ▸ h.hash, k2 ▸ h.hash⟩, rfl⟩
theorem tree_node_spec {h S ctx} (f : Fine S) (hh : HashersIs h S ctx) (a b : Digest) : h.node.node a b ⦃ d =>
    Padded d (treeNode cshake S (used S.hash a) (used S.hash b)) ⦄ := by
  unfold glaze_proof.hash.Hasher.node
  have := f.bounds.hash
  have o := hh.out.2
  step with start_spec h.node as ⟨x, hx⟩
  step as ⟨s, e, _⟩
  step with after_absorb x s (hx ▸ hh.node) as ⟨x1, t1⟩
  step as ⟨s', e', _⟩
  step with after_absorb x1 s' t1 as ⟨x2, t2⟩
  rw [head_of e, head_of e', o, List.nil_append] at t2
  exact end_short _ x2 _ t2 o (by omega)
theorem tree_leaf_spec {h S ctx} (f : Fine S) (hh : HashersIs h S ctx) (p : Usize) (hp : p.val < 2 ^ 32) (v : Slice Fp) (V : List F)
    (hv : Holds v.val V) (salt : Slice U8) (hs : salt.val = []) : glaze_proof.pcs.leaf h p v salt ⦃ d => Padded d (treeLeaf cshake S ctx p.val V) ⦄ := by
  unfold glaze_proof.pcs.leaf
  step with start_spec h.leaf as ⟨x, hx⟩
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨s, hs'⟩
  step with after_absorb x s (hx ▸ hh.leaf) as ⟨x1, t1⟩
  step with after_elements x1 v V t1 hv as ⟨x2, t2⟩
  step with after_absorb x2 salt t2 as ⟨x3, t3⟩
  have : i.val = p.val := by rw [hi, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hp
  rw [hs, hs', to_slice_val, ha, le4, this, bytes_nil, List.append_nil] at t3
  exact end_short _ x3 _ t3 hh.out.1 f.bounds.hash.2
section
variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem test_challenge_runs (c : Slice U8) (hc : c.length ≤ 136) (root : Digest) (x : Bytes) (hr : Padded root x ∧ x.length = S.hash) :
    Runs (argument.test_challenge su c root) (testChallenge cshake S (bytes c.val) x) fun r y => Rows r.val y := by
  unfold argument.test_challenge glaze_proof.pcs.test_challenge testChallenge
  have := h.fine.bounds.hash
  have := h.p.hash
  refine Runs.step ?_
  step as ⟨s, hs⟩
  refine Runs.step (spec_mono (labelled_after s "glaze-joined/degree-test" (by rw [hs]; decide) (by decide) (by rw [hs]; simp)) fun t ht => ?_)
  refine Runs.step (spec_mono (after_string t c ht (by omega)) fun t1 ht1 => ?_)
  refine Runs.step ?_
  step as ⟨s3, e, n3⟩
  refine Runs.step (spec_mono (after_string t1 s3 ht1 (by omega)) fun t2 ht2 => ?_)
  rw [head_of e, h.p.hash, Padded.used' hr, List.nil_append, ← strings_two] at ht2
  refine Runs.step (spec_mono (after_finish t2 ht2) fun s5 g => ?_)
  rw [← h.shape.eta, ← h.shape.nr, ← Option.map_id' (x := Glaze.Argument.matrix _ _ _)]
  refine Runs.map (sample_rows_runs s5 g _ _) ?_
  rintro ⟨v, _⟩ y - hv
  exact (spec_ok _).2 hv
theorem sum_new : argument.Sum.new su ⦃ x => SumIs x 0 S.rows pairs ⦄ := by
  unfold argument.Sum.new
  have big := usize_big
  have := h.fine.bounds.rows
  have r := h.p.rows
  have w := h.p.width
  have l : su.pairs.val.length = pairs.length := by rw [← h.listed]; simp [pairsOf]
  have := h.inside.1
  have : su.p.rows.val * su.p.width.val ≤ Usize.max := by rw [w]; omega
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec Fp.Insts.CoreCloneClone Fp.ZERO i rfl as ⟨v, hv, _⟩
  have : su.pairs.len.val * su.p.width.val ≤ Usize.max := by rw [w]; simp; omega
  step as ⟨i2, h2⟩
  step with alloc.vec.from_elem_spec Fp.Insts.CoreCloneClone Fp.ZERO i2 rfl as ⟨v1, hv1, _⟩
  refine ⟨?_, ?_, Glaze.zero_canon, by simp [Glaze.zero_fp]⟩
  · have := Holds.replicate i.val Glaze.zero_canon Glaze.zero_fp
    rw [← hv] at this
    convert this using 1
    exact List.eq_replicate_iff.2 ⟨by rw [hi, r, w, mul_comm]; simp, by simp +contextual⟩
  · have := Holds.replicate i2.val Glaze.zero_canon Glaze.zero_fp
    rw [← hv1] at this
    convert this using 1
    refine List.eq_replicate_iff.2 ⟨by rw [h2, w]; simp [List.length_flatMap, l], by simp +contextual⟩
theorem combinations_runs {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (n : Usize) :
    Runs (argument.combinations su t n) (Glaze.Argument.matrix (Glaze.Argument.challenges cshake l T "combinations") S.mixes n.val)
      fun r y => Rows r.val y := by
  unfold argument.combinations
  refine Runs.step ?_
  step as ⟨s, hs⟩
  refine Runs.step (spec_mono (tag_stream t s "combinations" ht (by rw [hs]; decide) (by rw [hs]; simp)) fun s5 g => ?_)
  rw [← h.p.mixes, ← Option.map_id' (x := Glaze.Argument.matrix _ _ _)]
  refine Runs.map (sample_rows_runs s5 g _ _) ?_
  rintro ⟨v, _⟩ y - hv
  exact (spec_ok _).2 hv
end
theorem work_digest_spec {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) :
    argument.work_digest t ⦃ d => bytes d.val = read (Glaze.Argument.challenges cshake l T "work") 0 64 ⦄ := by
  unfold argument.work_digest
  step as ⟨s, hs⟩
  step with tag_stream t s "work" ht (by rw [hs]; decide) (by rw [hs]; simp) as ⟨s1, g⟩
  step as ⟨s2, back, h3, h4⟩
  step with Mldsa.squeeze_spec s1 s2 g as ⟨z, y, e1, e2, e3⟩
  have n : s2.val.length = 64 := by rw [h3]; simp
  have b : (back y).val = y.val := by
    rw [h4]; simp only [Array.from_slice]
    rw [dif_pos (by rw [e1, n]; rfl)]; simp
  step as ⟨d, hd⟩
  rw [hd, b, e2, n]
theorem worked_spec (lab : Slice U8) (step : String) (hl : bytes lab.val = Glaze.label step ∧ 0 < lab.length ∧ lab.length < 32) (bits : U32) (hb : bits.val < 32)
    (d : Digest) (n : U32) : let f := cshake step (bytes d.val ++ eight n.val)
    argument.worked lab bits d n ⦃ o => if Works f bits.val then ∃ s ∈ o, Gives s f 4 else o = none ⦄ := by
  intro f
  unfold argument.worked mldsa.keccak.Xof.with
  have ne : Glaze.label step ≠ [] := fun e => by have := congrArg List.length hl.1; rw [e, bytes_length] at this; simp at this hl; simp_all
  step with labelled_after lab step hl.1 ne (by omega) as ⟨x, hx⟩
  step as ⟨s, hs⟩
  step with after_absorb x s hx as ⟨x1, t1⟩
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨s1, hs1⟩
  step with after_absorb x1 s1 t1 as ⟨x2, t2⟩
  have e : bytes s1.val = eight n.val := by
    rw [hs1, to_slice_val, ha, toLE_bytes 8 i.bv, show i.bv.toNat = n.val from (show i.val = n.val by rw [hi]; simp)]; rfl
  rw [e, hs, to_slice_val, List.nil_append] at t2
  step with after_finish x2 t2 as ⟨s2, g⟩
  step as ⟨s3, back, h3, h4⟩
  step with Mldsa.squeeze_spec s2 s3 g as ⟨z, y, e1, e2, e3⟩
  have n4 : s3.val.length = 4 := by rw [h3]; simp
  have b : (back y).val = y.val := by
    rw [h4]; simp only [Array.from_slice]
    rw [dif_pos (by rw [e1, n4]; rfl)]; simp
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have p : 2 ^ bits.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hb
  have v2 : i2.val = 2 ^ bits.val := by rw [h2, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using p)
  have : 0 < 2 ^ bits.val := by positivity
  step as ⟨i3, h3'⟩
  step as ⟨i4, h4'⟩
  have v1 : i1.val = number (read f 0 4) := by
    show i1.bv.toNat = _
    rw [h1, BitVec.toNat_cast, fromLE_toNat, b, e2, n4]
  have v4 : i4.val = number (read f 0 4) % 2 ^ bits.val := by rw [h4', Scalar.and_low (k := bits.val) (by rw [h3', v2]), v1]
  rw [n4] at e3
  split
  · rename_i c
    exact (spec_ok _).2 (by rw [if_pos (show Works f _ by rw [Works, ← v4, c]; rfl)]; exact ⟨z, rfl, e3⟩)
  · rename_i c
    exact (spec_ok _).2 (by rw [if_neg fun w : Works f _ => c (UScalar.eq_of_val_eq (v4.trans w))])
theorem absorb_polys_spec {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (q : Slice Fps) (Q : List (List F)) (hq : Rows q.val Q) :
    argument.absorb_polys t q ⦃ y => After y.x l (T ++ Q.flatMap (Glaze.Argument.taggedF "polynomial")) ⦄ := by
  unfold argument.absorb_polys argument.absorb_polys_loop
  have n := hq.length_eq
  refine index_loop _ (fun k (y : glaze_proof.hash.Transcript) => After y.x l (T ++ (Q.take k).flatMap (Glaze.Argument.taggedF "polynomial")))
    _ _ _ _ (by simp) (by simpa using ht) ?_ ?_
  · intro i it it' y hi e hy
    have hi : i.val < q.val.length := by simpa using hi
    simp only [argument.absorb_polys_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    step with tag_fps y s v.deref Q[i.val] "polynomial" hy (by rw [hs]; decide) (by rw [hs]; simp)
      (by rw [deref_val, hv]; exact List.Forall₂.get hq hi (by omega)) as ⟨z, hz⟩
    exact ⟨z, rfl, by rwa [List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]⟩
  · intro it it' y e hy
    simp only [argument.absorb_polys_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp; omega)] at hy
theorem absorb_values_spec {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (n : U32) (v m : Slice Fp) (V W : List F)
    (hv : Holds v.val V) (hm : Holds m.val W) : argument.absorb_values t n v m ⦃ y => After y.x l
      (T ++ Glaze.Argument.taggedN "counter" n.val ++ Glaze.Argument.taggedF "values" V ++ Glaze.Argument.taggedF "masked values" W) ⦄ := by
  unfold argument.absorb_values
  step as ⟨s, hs⟩
  step as ⟨i, hi⟩
  step with tag_number t s i "counter" ht (by rw [hs]; decide) (by rw [hs]; simp) as ⟨t1, h1⟩
  step as ⟨s1, hs1⟩
  step with tag_fps t1 s1 v V "values" h1 (by rw [hs1]; decide) (by rw [hs1]; simp) hv as ⟨t2, h2⟩
  step as ⟨s2, hs2⟩
  rw [show i.val = n.val by rw [hi]; simp] at h2
  exact tag_fps t2 s2 m W "masked values" h2 (by rw [hs2]; decide) (by rw [hs2]; simp) hm

end Refine.GlazeJoined
