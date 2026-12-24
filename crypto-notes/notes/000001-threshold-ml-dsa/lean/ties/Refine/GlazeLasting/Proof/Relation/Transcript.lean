import Refine.GlazeLasting.Proof.Relation.Lay
import Refine.GlazeJoined.Proof.Relation.Verify
/-! # The transcript, the matrix of the test and the reading of a proof -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

variable {W L : ℕ}
theorem plain_digest : relation.PLAIN.digest.val = 48 := by unfold relation.PLAIN; exact narrow_is.block.hash
theorem words_of {s} (h : InputOk s) : Canon s.score ∧ Words s.lambda.val ∧ Words s.link.val :=
  ⟨h _ (by simp), fun w m => h w (by simp [m]), fun w m => h w (by simp [m])⟩
theorem with_mask_spec {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (v : Slice Fp) (V : List F) (hv : Holds v.val V) :
    relation.with_mask t v ⦃ t' s => After t'.x l (withMask T V) ∧ Gives s (challenges cshake l (withMask T V) "matrix") 0 ⦄ :=
  with_mask_eq ▸ with_mask_spec' t ht v V hv
theorem leaf_digest_spec {p} {S : Sizes W L} (h : Lay p S) (c : Slice U8) (hc : c.length < 2 ^ 30) (a : U64) (salt : Std.Array U8 32#usize) (v : Slice Fp)
    (V : List F) (hv : Holds v.val V) : relation.leaf_digest p c a salt v ⦃ d => Short d (leafDigest cshake (bytes c.val) a.val (bytes salt.val) V) ⦄ := by
  unfold relation.leaf_digest
  step as ⟨s, hs⟩
  step with context_spec s c "glaze-lasting/leaf" p.digest (by rw [hs]; decide) (by decide) (by rw [hs]; simp) hc as ⟨k, k1, k2⟩
  step with start_spec k as ⟨x, hx⟩
  step as ⟨b, hb⟩
  step as ⟨s1, e1⟩
  step with after_absorb x s1 (hx ▸ k1) as ⟨x1, h1⟩
  step as ⟨s2, e2⟩
  step with after_absorb x1 s2 h1 as ⟨x2, h2⟩
  step with after_elements x2 v V h2 hv as ⟨x3, h3⟩
  refine spec_mono (end_padded k x3 48 h3 (by rw [k2, h.hash.1]) (by omega)) fun d hd => ⟨?_, read_length ..⟩
  rwa [e1, e2, to_slice_val, to_slice_val, hb, show bytes (List.map UScalar.mk a.bv.toLEBytes) = le 8 a.val from toLE_bytes 8 a.bv] at hd
theorem absorb_later_spec {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) {m} {S : Sizes W L} {ctx M} (hm : SentIs m S ctx M) :
    relation.absorb_later t m ⦃ t' => After t'.x l (T ++ taggedF "z" (residues M.z) ++ taggedF "later" M.later ++ tagged "bits" (M.flips.flatMap (le 1))) ⦄ := by
  unfold relation.absorb_later
  step as ⟨s, hs⟩
  rw [residues_eq]
  step with residues_spec m.z.deref (fun x q => lt_of_le_of_lt (hm.z.2.2 x.val (hm.z.1 ▸ List.mem_map_of_mem (by simpa using q))) (by norm_num)) as ⟨v, hv⟩
  step as ⟨z, hz⟩
  step as ⟨v1, h1⟩
  step with tag_fps t s v1.deref (residues M.z) "z" ht (by rw [hs]; decide) (by rw [hs]; simp) (by rw [deref_val, h1, hz, ← hm.z.1]; simpa using hv) as ⟨t1, a1⟩
  step as ⟨s3, hs⟩
  step with tag_fps t1 s3 m.later.deref M.later "later" a1 (by rw [hs]; decide) (by rw [hs]; simp) (by simpa using hm.later.1) as ⟨t2, a2⟩
  step as ⟨s5, hs⟩
  have fl : m.flips.val.length = 215 := by rw [← hm.flips.2.1, ← hm.flips.1, nats_length]
  refine spec_mono (tag_bytes t2 s5 m.flips.deref "bits" a2 (by rw [hs]; decide) (by rw [hs]; simp) (by simp [fl])) fun y hy => ?_
  rwa [deref_val, ← bytes_nats, hm.flips.1] at hy
theorem challenge_loop (a : Std.Array I64 256#usize) (v : alloc.vec.Vec U8) (hv : v.val = []) : relation.opening_loop0 ⟨0#usize, 256#usize⟩ a v ⦃ r =>
    bytes r.val = (ints a.val).flatMap (fun x => le 1 (x % 2 ^ 8).toNat) ∧ r.val.length = 256 ⦄ := by
  unfold relation.opening_loop0
  have := @usize_big
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = ((ints a.val).take k).flatMap (fun x => le 1 (x % 2 ^ 8).toNat) ∧
    r.val.length = k) _ _ _ _ (by simp) ⟨by simp [hv], by simp [hv]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 256 := hi
    simp only [relation.opening_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    step as ⟨b, hb⟩
    refine ⟨b, rfl, ?_, by rw [hb, List.length_append, h2]; rfl⟩
    rw [hb, bytes_append, h1, flatMap_take _ _ (by simpa using hi), bytes_cons, bytes_nil, ← le_one, hw, IScalar.hcast_val_eq, hu]
    simp [ints]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [relation.opening_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_, h2⟩
    rwa [List.take_of_length_le (by simp)] at h1
theorem rotation_loop (c : alloc.vec.Vec I16) (n : Usize) (hn : n.val = c.val.length) (hc : n.val < 2 ^ 30) (v : alloc.vec.Vec U8) (hv : v.val = []) :
    relation.opening_loop1 ⟨0#usize, n⟩ c v ⦃ r => bytes r.val = (ints c.val).flatMap (fun x => le 2 (x % 2 ^ 16).toNat) ∧ r.val.length = 2 * n.val ⦄ := by
  unfold relation.opening_loop1
  have := @usize_big
  refine index_loop _ (fun k (a : alloc.vec.Vec U8) => bytes a.val = ((ints c.val).take k).flatMap (fun x => le 2 (x % 2 ^ 16).toNat) ∧
    a.val.length = 2 * k) _ _ _ _ (by simp) ⟨by simp [hv], by simp [hv]⟩ ?_ ?_
  · rintro i it it' a hi e ⟨h1, h2⟩
    simp only [relation.opening_loop1.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨s, hs⟩
    have ls : s.val.length = 2 := by rw [hs]; simp
    step as ⟨b, hb⟩
    refine ⟨b, rfl, ?_, by rw [hb, List.length_append]; omega⟩
    rw [hb, bytes_append, h1, flatMap_take _ _ (by simp; omega), hs, to_slice_val, hw, le2, hv, IScalar.hcast_val_eq, hu]
    simp [ints]
  · rintro it it' a e ⟨h1, h2⟩
    simp only [relation.opening_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨a, rfl, ?_, h2⟩
    rwa [List.take_of_length_le (by simp; omega)] at h1
theorem opening_spec {s} {S : Sizes W L} (hS : S.hash = 48) (hs : InputOk s) (hf : (input s).Formed) {m M} (hm : HeadIs m S (input s).context M) :
    relation.opening s m ⦃ t => After t.x label (opening cshake S (input s) M) ⦄ := by
  unfold relation.opening
  obtain ⟨w1, w2, w4⟩ := words_of hs
  obtain ⟨f1, -, -, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, -⟩ := hf
  simp only [input, ints_length] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh : relation.PLAIN.digest.val = 48 := plain_digest
  have hb : relation.PLAIN.digest.val ≤ m.block.to_slice.length := by simp; omega
  step as ⟨s0, e⟩
  step with transcript_new s0 "glaze-lasting/proof" (by rw [e]; decide) (by decide) (by rw [e]; simp) as ⟨t, h0⟩
  step as ⟨s1, e⟩
  step as ⟨s2, e2⟩
  step with tag_bytes t s1 s2 "context" h0 (by rw [e]; decide) (by rw [e]; simp) (by rw [e2]; simp) as ⟨t1, h1⟩
  step as ⟨s3, e⟩
  step as ⟨s4, e4, n4⟩
  step with tag_bytes t1 s3 s4 "block" h1 (by rw [e]; decide) (by rw [e]; simp) (by simp at hb; omega) as ⟨t2, h2⟩
  step as ⟨s5, e⟩
  step as ⟨s6, e6⟩
  step with tag_bytes t2 s5 s6 "binding" h2 (by rw [e]; decide) (by rw [e]; simp) (by rw [e6]; simp) as ⟨t3, h3⟩
  step as ⟨s7, e⟩
  step with tag_number t3 s7 s.attempt "attempt" h3 (by rw [e]; decide) (by rw [e]; simp) as ⟨t4, h4⟩
  step as ⟨s8, e⟩
  step as ⟨s9, e9⟩
  rw [residues_eq]
  step with residues_spec s9 (by
    rw [abs_lt] at f8; rw [e9]; simp [abs_lt]; omega) as ⟨v, hv⟩
  step with tag_fps t4 s8 v.deref _ "row" h4 (by rw [e]; decide) (by rw [e]; simp) (by simpa using hv) as ⟨t5, h5⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with challenge_loop s.c (alloc.vec.Vec.with_capacity U8 i1) rfl as ⟨b1, c1, l1⟩
  step as ⟨s11, e⟩
  step with tag_bytes t5 s11 b1.deref "challenge" h5 (by rw [e]; decide) (by rw [e]; simp) (by simp [l1]) as ⟨t6, h6⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step as ⟨i2, hi2⟩
  rw [d] at hi2
  step with rotation_loop s.rotation i2 (by rw [hi2]; exact f1.symm) (by omega) (alloc.vec.Vec.new U8) rfl as ⟨b3, c3, l3⟩
  step as ⟨s13, e⟩
  step with tag_bytes t6 s13 b3.deref "rotation" h6 (by rw [e]; decide) (by rw [e]; simp) (by simp [l3]; omega) as ⟨t7, h7⟩
  step as ⟨s15, e⟩
  step as ⟨s16, e16⟩
  step with tag_bytes t7 s15 s16 "shifts" h7 (by rw [e]; decide) (by rw [e]; simp) (by rw [e16]; simp) as ⟨t8, h8⟩
  step as ⟨s17, e⟩
  step as ⟨s18, e18⟩
  step with tag_fps t8 s17 s18 _ "lambda" h8 (by rw [e]; decide) (by rw [e]; simp) (by rw [e18, to_slice_val]; exact holds_four w2) as ⟨t10, h10⟩
  step as ⟨s19, e⟩
  step as ⟨s20, e20⟩
  step with tag_fps t10 s19 s20 [fp s.score] "score" h10 (by rw [e]; decide) (by rw [e]; simp) (by rw [e20]; exact Holds.single w1 rfl) as ⟨t11, h11⟩
  step as ⟨s21, e⟩
  step as ⟨s22, e22⟩
  step with tag_fps t11 s21 s22 _ "link" h11 (by rw [e]; decide) (by rw [e]; simp) (by rw [e22, to_slice_val]; exact holds_four w4) as ⟨t12, h12⟩
  step as ⟨s23, e⟩
  step with tag_fps t12 s23 m.leaf.deref _ "leaf" h12 (by rw [e]; decide) (by rw [e]; simp) (by simpa using hm.leaf.1) as ⟨t13, h13⟩
  step as ⟨s25, e⟩
  step as ⟨s26, e26⟩
  refine spec_mono (tag_bytes t13 s25 s26 "salt" h13 (by rw [e]; decide) (by rw [e]; simp) (by rw [e26]; simp)) fun y hy => ?_
  have bl := used_padded hm.block
  rw [blockDigest, short, read_length, ← short, ← blockDigest, hS] at bl
  have sh : bytes s.shifts.val = le 1 s.shifts.val[0]!.val ++ le 1 s.shifts.val[1]!.val := by
    obtain ⟨x, y, q⟩ := List.length_eq_two.1 (show s.shifts.val.length = 2 by simp)
    rw [q]; simp [le_one]
  rw [e2, e6, e16, e26, e9, head_of e4, hh, bl, deref_val, deref_val, c1, c3, ← ip_toList] at hy
  simp only [to_slice_val, sh, hm.salt, List.nil_append] at hy
  exact hy
theorem matrix_runs {T} (s : mldsa.keccak.Stream) (hs : Gives s (challenges cshake label T "matrix") 0) :
    Runs (glaze_joined.short.matrix relation.TEST s) (testMatrix cshake T) fun r y => ints r.1.val = y := by
  unfold glaze_joined.short.matrix glaze_joined.short.matrix_loop testMatrix many
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rows := test_rows.1
  have big := @usize_big
  refine Glaze.Runs.step ?_
  step as ⟨n, hn⟩
  refine Glaze.Runs.step ?_
  step as ⟨g, hg, lg⟩
  rw [← rows]
  refine runs_map (Glaze.Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec I16) => Gives x.1 _ j ∧
    x.2.val.length = 257 * relation.TEST.rows.val ∧ ints (x.2.val.take (257 * xs.length)) = xs.flatten) (fun (r : alloc.vec.Vec I16 × mldsa.keccak.Stream) y => ints r.1.val = y.1.flatten)
    relation.TEST.rows (s, g) 0 ⟨hs, by rw [show g.val.length = n.val from lg, hn, d, mul_comm], rfl⟩ ?_ ?_)
  · rintro k it it' ⟨t, v⟩ xs j hk e lx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [glaze_joined.short.matrix_loop.body, e, bind_tc_ok]
    refine Glaze.Runs.step ?_
    step as ⟨i, hi⟩
    refine Glaze.Runs.step ?_
    step as ⟨i1, hi1⟩
    refine Glaze.Runs.step ?_
    step as ⟨i2, hi2⟩
    rw [d] at hi hi2
    obtain ⟨⟨u, back⟩, e1, -, u2, u3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i, i2⟩ v.slice
      (show i.val ≤ i2.val by omega) (show i2.val ≤ v.val.length by omega))
    have e2 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice I16) v ⟨i, i2⟩ = ok (u, fun t => ⟨back t⟩) := by
      simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, e1, bind_tc_ok, pure]
    dsimp only at u2 u3
    rw [e2, bind_tc_ok, ← Option.map_id' (x := matrixRow _ j)]
    refine Glaze.Runs.map (matrix_row_runs t h1 u (by omega)) ?_
    rintro ⟨t', y⟩ q - ⟨a1, a2, a3⟩
    have ly : y.val.length = 257 := a2
    have bv : (back y).val = v.val.take (257 * k.val) ++ (y.val ++ v.val.drop (257 * k.val + 257)) := by
      have lt : (v.val.take (257 * k.val)).length = i.val := by rw [List.length_take]; omega
      rw [u3, Slice.setSlice!_val, show v.slice.val = v.val.take (257 * k.val) ++ v.val.drop (257 * k.val) from (List.take_append_drop ..).symm, ← lt,
        setSlice_at _ _ _ (by rw [List.length_drop]; omega), List.drop_drop, ly]
    refine (spec_ok _).2 ⟨_, rfl, a3, ?_, ?_⟩
    · show (back y).val.length = _
      rw [bv]; simp; omega
    · show ints ((back y).val.take _) = _
      rw [bv, ← List.append_assoc, List.take_left' (by simp; omega), List.flatten_append, ← h3, ← a1, lx]
      simp [ints]
  · rintro it it' ⟨t, v⟩ xs j e lx ⟨h1, h2, h3⟩
    simp only [glaze_joined.short.matrix_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← h3, List.take_of_length_le (by dsimp only at h2 ⊢; omega)]⟩
theorem testMatrix_good {H T G} (h : testMatrix H T = some G) : G.length = 70 * 257 ∧ ∀ x ∈ G, |x| ≤ 190 := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have a := draws_all (Q := fun r : List ℤ => r.length = 257 ∧ ∀ x ∈ r, |x| ≤ 190) (fun _ _ e => matrixRow_good e) e
  refine ⟨?_, fun x m => ?_⟩
  · rw [List.length_flatten, List.map_congr_left fun r m => (a r m).1, List.map_const', List.sum_replicate, Glaze.draws_length e, smul_eq_mul]
  · obtain ⟨r, m1, m2⟩ := List.mem_flatten.1 m
    exact (a r m1).2 x m2
attribute [local irreducible] softs readF readB in
theorem readEntries_eq (B root : Bytes) (test : List F) (s) : readEntries B root test s =
    let c := readF B 264 s; let d := readB B 32 c.2
    let e := readF B 70 d.2; let f := softs 70 ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26) e.2; let g := readF B 133 f.2
    let h := softs 215 (readN B 1) g.2
    (⟨root, test, c.1, d.1, e.1, f.1, g.1, h.1⟩, h.2) := rfl
attribute [local irreducible] softs readF readB in
theorem read_entries_spec (w64 : Words64) {p} {S : Sizes W L} (h : Lay p S) (c : Slice U8) (hc : c.length ≤ 136) (root : Digest) (x : Bytes) (hx : Short root x)
    (test : Fps) (V : List F) (hv : Holds test.val V) {B : Bytes} (hB : B.length < 2 ^ 32) {s} (r2 : glaze_proof.pack.Reader) (c3 : At B r2 s) :
    relation.read_entries p c root test r2 ⦃ m r' => SentIs m S (bytes c.val) (readEntries B x V s).1 ∧ At B r' (readEntries B x V s).2 ∧
      ∀ y ∈ (readEntries B x V s).1.z, |y| ≤ 2 ^ 25 ⦄ := by
  unfold relation.read_entries relation.read_entries_loop0 relation.read_entries_loop1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pl, pt, -⟩ := places_val
  obtain ⟨rows, zb⟩ := test_rows
  have big := @usize_big
  rw [readEntries_eq, constants.2.2.2.2.2.2.2.1]
  step with h.digest c hc root x hx test.deref V (by rw [deref_val]; exact hv) as ⟨block, hb⟩
  step with soft_fps w64 hB r2 c3 relation.LEAF as ⟨leaf, r3, d1, d2, d3⟩
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  step with soft_bytes w64 hB r3 d3 32#usize as ⟨v, r4, e1, e2, e3⟩
  have lv : (Array.repeat 32#usize 0#u8).to_slice.length = v.deref.length := by rw [Slice.length, Slice.length, deref_val, to_slice_val, Array.repeat_val, List.length_replicate]; exact e2.symm
  step as ⟨s3, e4⟩
  step with soft_fps w64 hB r4 e3 relation.TEST.rows as ⟨masked, r5, f1, f2, f3⟩
  step as ⟨z, hz, lz⟩
  have k1 := soft_loop (fun x => relation.read_entries_loop0.body x.1 x.2.1 x.2.2) ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26)
    (fun (z : alloc.vec.Vec I64) xs => z.val.length = relation.TEST.rows.val ∧ ints (z.val.take xs.length) = xs ∧ ∀ x ∈ xs, |x| ≤ 2 ^ 25) z.len r5 z _ f3
    ⟨lz, rfl, nofun⟩ ?_ ?_
  rotate_left
  · rintro k it it' r y s xs hk e at' lx ⟨q1, q2, q3⟩
    have hk : k.val < y.val.length := by have : z.val.length = _ := lz; simp at hk; omega
    simp only [relation.read_entries_loop0.body, e, bind_tc_ok]
    step with soft_bits w64 hB r at' relation.TEST.z_bits (by omega) as ⟨x, r', g1, g2, g3⟩
    rw [zb] at g1 g2 g3
    step as ⟨x2, e2⟩
    have v2 : x2.val = x.val := by rw [e2, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp only [IScalarTy.numBits] <;> omega
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have v4 : i4.val = 2 ^ 25 := by rw [e4, show i3.val = 25 by omega]; simp [I64.size, I64.numBits]; decide
    step as ⟨u, hu⟩
    step as ⟨_, back, _, hb⟩
    have vu : u.val = (((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26 : Soft ℤ) s).1 := by rw [hu, v2, v4, g1]; rfl
    refine ⟨r', _, rfl, g3, by simp [hb, q1], ?_, fun x m => ?_⟩
    · rw [hb, alloc.vec.Vec.set_val_eq, List.length_append, List.length_singleton, lx, List.take_succ_eq_append_getElem (by simpa using hk),
        List.getElem_set_self, List.take_set_of_le le_rfl, ← vu, ← q2, lx]
      simp [ints]
    · rcases List.mem_append.1 m with m | m
      · exact q3 x m
      · rw [List.mem_singleton.1 m, ← vu, abs_le]; omega
  · intro it it' r v e
    simp only [relation.read_entries_loop0.body, e, bind_tc_ok]; rfl
  rw [show z.len.val = relation.TEST.rows.val by simpa using lz] at k1
  step with k1 as ⟨s4, i2, b, z1, g1, g2, g3, g4⟩
  step with soft_fps w64 hB ⟨s4, i2, b⟩ g4 relation.LATER as ⟨later, r6, j1, j2, j3⟩
  have k2 := soft_loop (fun x => relation.read_entries_loop1.body x.1 x.2.1 x.2.2) (readN B 1)
    (fun (y : alloc.vec.Vec U8) xs => nats y.val = xs ∧ ∀ x ∈ xs, x ≤ 1) 215#usize r6 (alloc.vec.Vec.with_capacity U8 215#usize) _ j3 ⟨rfl, nofun⟩ ?_ ?_
  rotate_left
  · rintro k it it' r y s xs hk e at' lx ⟨q1, q2⟩
    have : y.val.length = k.val := by rw [← lx, ← q1, nats_length]
    simp only [relation.read_entries_loop1.body, e, bind_tc_ok]
    step with soft_bits w64 hB r at' 1#u32 (by decide) as ⟨x, r', g1, g2, g3⟩
    step as ⟨x2, e2⟩
    step as ⟨y', hy⟩
    have v2 : x2.val = (readN B 1 s).1 := by rw [e2, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega), g1]
    refine ⟨r', y', rfl, g3, by rw [hy, ← q1, ← v2]; simp [nats], fun x m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact q2 x m
    · rw [List.mem_singleton.1 m, ← g1]; omega
  · intro it it' r v e
    simp only [relation.read_entries_loop1.body, e, bind_tc_ok]; rfl
  step with k2 as ⟨s5, i3, b', flips, n1, n2, n3⟩
  simp only [show (215#usize).val = 215 from rfl, pt, pl, rows, show (32#usize).val = 32 from rfl] at d1 e1 f1 g1 g2 g3 j1 n1 n2 n3
  rw [softs_length, ← g1, List.take_length, g1] at g2
  refine ⟨⟨⟨hx, hv, hb, ⟨d1, readF_length ..⟩, ?_⟩, ⟨f1, readF_length ..⟩, ⟨g2, softs_length .., fun x m => (g3 x m).trans (by norm_num)⟩,
    ⟨j1, readF_length ..⟩, n1, softs_length .., n2⟩, n3, g3⟩
  rw [Array.from_slice_val _ _ (by rw [e4, deref_val]; exact e2), e4, deref_val]; exact e1

end Refine.GlazeLasting.Rel
