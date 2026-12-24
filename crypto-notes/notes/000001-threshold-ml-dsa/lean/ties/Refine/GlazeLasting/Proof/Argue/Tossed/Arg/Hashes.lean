import Refine.GlazeJoined.Proof.Arg.Hashes
import Refine.GlazeLasting.Proof.Argue.Tossed.Sizes
import Refine.GlazeLasting.Proof.Argue.Tossed.Arg.Bounds
import Refine.GlazeProof.Proof.HashDraws
/-! # The hashes of an argument -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (labelled_after after_string after_absorb after_elements after_finish strings_two context_spec new_spec' start_spec head_of le4
  sample_rows_runs tag_stream tag_fps tag_number)
attribute [local irreducible] Glaze.Runs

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
end Refine.GlazeLasting.Argue.Tossed
