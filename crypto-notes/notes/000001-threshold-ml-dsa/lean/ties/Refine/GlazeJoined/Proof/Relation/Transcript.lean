import Refine.GlazeJoined.Proof.Relation.Places
import Refine.GlazeJoined.Proof.Roots
import Refine.GlazeProof.Proof.Hash
/-! # The transcripts of the two proofs, and the digest of a leaf -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

theorem used_padded {d : Digest} {x : Bytes} (h : Padded d x) : used x.length d = x := by rw [Glaze.Argument.used, h, List.take_left]
theorem ofFn_four (a : Fours) : List.ofFn (fourOf a) = a.val.map fp := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < a.val.length := by simpa using h2
  rw [List.getElem_ofFn]
  simp [fourOf, Glaze.four, List.getElem?_eq_getElem this]
theorem holds_four {a : Fours} (h : Words a.val) : Holds a.val (List.ofFn (fourOf a)) := ofFn_four a ▸ Holds.of h
theorem end_padded {l T} (h : glaze_proof.hash.Hasher) (x : mldsa.keccak.Xof) (n : ℕ) (hx : After x l T) (ho : h.out.val = n) (hn : n ≤ 64) :
    h.end x ⦃ d => Padded d (short cshake n l T) ⦄ := by
  refine spec_mono (Glaze.Argument.end_spec h x { level192 with hash := n } hx ho hn) fun d hd => ?_
  rw [Padded, hd, short, read_length]; rfl
theorem leaf_digest_spec' {l L} (h : LayoutIs l L) (c : Slice U8) (hc : c.length < 2 ^ 30) (a : U64) (salt : Std.Array U8 32#usize) (v : Slice Fp)
    (V : List F) (hv : Holds v.val V) : relation.leaf_digest l c a salt v ⦃ d => Padded d (leafDigest cshake L (bytes c.val) a.val (bytes salt.val) V) ⦄ := by
  unfold relation.leaf_digest
  step as ⟨s, hs⟩
  step with context_spec s c "glaze-joined/leaf" l.block.digest (by rw [hs]; decide) (by decide) (by rw [hs]; simp) hc as ⟨k, k1, k2⟩
  step with start_spec k as ⟨x, hx⟩
  step as ⟨b, hb⟩
  step as ⟨s1, e1⟩
  step with after_absorb x s1 (hx ▸ k1) as ⟨x1, h1⟩
  step as ⟨s2, e2⟩
  step with after_absorb x1 s2 h1 as ⟨x2, h2⟩
  step with after_elements x2 v V h2 hv as ⟨x3, h3⟩
  refine spec_mono (end_padded k x3 L.block.hash h3 (by rw [k2, h.block.hash]) (by have := (rows_of h).2.2.2.2.1; omega)) fun d hd => ?_
  rwa [e1, e2, to_slice_val, to_slice_val, hb, show bytes (List.map UScalar.mk a.bv.toLEBytes) = le 8 a.val from toLE_bytes 8 a.bv] at hd
theorem with_mask_spec' {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (v : Slice Fp) (V : List F) (hv : Holds v.val V) :
    relation.with_mask t v ⦃ t' s => After t'.x l (withMask T V) ∧ Gives s (challenges cshake l (withMask T V) "matrix") 0 ⦄ := by
  unfold relation.with_mask glaze_proof.hash.Transcript.Insts.CoreCloneClone.clone
  simp only [bind_assoc_eq, bind_tc_ok]
  step with Mldsa.xof_clone_spec t.x as ⟨x, hx⟩
  step as ⟨s, hs⟩
  step with tag_fps ⟨x⟩ s v V "masked y" (hx ▸ ht) (by rw [hs]; decide) (by rw [hs]; simp) hv as ⟨t2, h2⟩
  step as ⟨s1, hs⟩
  step with tag_stream t2 s1 "matrix" h2 (by rw [hs]; decide) (by rw [hs]; simp) as ⟨s2, h3⟩
  exact ⟨h2, h3⟩
theorem absorb_later_spec' {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) {m L ctx M} (hm : SentIs m L ctx M) :
    relation.absorb_later t m ⦃ t' => After t'.x l (T ++ taggedF "z" (residues M.z) ++ taggedF "later" M.later ++ tagged "bits" (M.flips.flatMap (le 1))) ⦄ := by
  unfold relation.absorb_later
  step as ⟨s, hs⟩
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
theorem row_holds {U : Upsilon} (hU : RowWords U) {j : ℕ} (hj : j < U.val.length) : Holds U.val[j].val (rowsOf U)[j]! := by
  rw [rowsOf, getElem!_pos (List.map _ _) _ (by simpa using hj), List.getElem_map]
  exact Holds.of fun w m => hU w (List.mem_flatMap.2 ⟨_, List.getElem_mem hj, m⟩)
theorem four_holds {a : Std.Array Fours 4#usize} (h : Words (a.val.flatMap (·.val))) {j : ℕ} (hj : j < a.val.length) :
    Holds a.val[j].val (List.ofFn (a.val.map fourOf)[j]!) := by
  rw [getElem!_pos (List.map _ _) _ (by simpa using hj), List.getElem_map]
  exact holds_four fun w m => h w (List.mem_flatMap.2 ⟨_, List.getElem_mem hj, m⟩)
theorem words_of {s L} (h : InputOk s L) : Canon s.score ∧ Words (s.lambda.val.flatMap (·.val)) ∧ Words s.tie.val ∧ Words s.link.val :=
  ⟨h.2.2 _ (by simp), fun w m => h.2.2 w (by simp only [List.mem_cons, List.mem_append, m]; simp), fun w m => h.2.2 w (by simp [m]),
    fun w m => h.2.2 w (by simp [m])⟩
theorem weights_loop {l T} (a : Std.Array Fours 4#usize) (ha : Words (a.val.flatMap (·.val))) (U : Upsilon) (hU : RowWords U)
    (t : glaze_proof.hash.Transcript) (ht : After t.x l T) : relation.opening_loop2 ⟨0#usize, 4#usize⟩ a U t ⦃ y => After y.x l
      (T ++ (List.range 4).flatMap fun j => taggedF "lambda" (List.ofFn (a.val.map fourOf)[j]!) ++ taggedF "upsilon" (rowsOf U)[j]!) ⦄ := by
  unfold relation.opening_loop2
  refine index_loop _ (fun k (y : glaze_proof.hash.Transcript) => After y.x l (T ++ (List.range k).flatMap fun j =>
    taggedF "lambda" (List.ofFn (a.val.map fourOf)[j]!) ++ taggedF "upsilon" (rowsOf U)[j]!)) _ _ _ _ (by simp) (by simpa using ht) ?_ ?_
  · intro j it it' y hj e h
    have hj : j.val < 4 := hj
    simp only [relation.opening_loop2.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨a2, e2⟩
    step as ⟨s1, e1⟩
    step with tag_fps y s s1 _ "lambda" h (by rw [hs]; decide) (by rw [hs]; simp) (by rw [e1, to_slice_val, e2]; exact four_holds ha _) as ⟨t1, h1⟩
    step as ⟨s2, hs⟩
    step as ⟨a3, e3⟩
    step as ⟨s3, e4⟩
    step with tag_fps t1 s2 s3 _ "upsilon" h1 (by rw [hs]; decide) (by rw [hs]; simp) (by rw [e4, to_slice_val, e3]; exact row_holds hU _) as ⟨t2, h2⟩
    refine ⟨t2, rfl, ?_⟩
    simpa only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using h2
  · intro it it' y e h
    simp only [relation.opening_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, h⟩

theorem opening_spec' {s L} (hs : InputOk s L) (hf : (input s).Formed) {m M} (hm : HeadIs m L (input s).context M) :
    relation.opening s m ⦃ t => After t.x "glaze-joined/proof" (opening cshake L (input s) M) ⦄ := by
  unfold relation.opening
  obtain ⟨w1, w2, w3, w4⟩ := words_of hs
  obtain ⟨f1, -, -, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, -⟩ := hf
  simp only [input, numbersOf, ints_length] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  have d := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh := hs.1.block.hash
  have hb : s.numbers.layout.block.digest.val ≤ m.block.to_slice.length := by have := (rows_of hs.1).2.2.2.2.1; simp; omega
  step as ⟨s0, e⟩
  step with transcript_new s0 "glaze-joined/proof" (by rw [e]; decide) (by decide) (by rw [e]; simp) as ⟨t, h0⟩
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
  step with weights_loop s.lambda w2 s.upsilon hs.2.1 t8 h8 as ⟨t9, h9⟩
  step as ⟨s17, e⟩
  step as ⟨s18, e18⟩
  step with tag_fps t9 s17 s18 _ "tie" h9 (by rw [e]; decide) (by rw [e]; simp) (by rw [e18, to_slice_val]; exact holds_four w3) as ⟨t10, h10⟩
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
  rw [blockDigest, short, read_length, ← short, ← blockDigest] at bl
  have sh : bytes s.shifts.val = le 1 s.shifts.val[0]!.val ++ le 1 s.shifts.val[1]!.val := by
    obtain ⟨x, y, q⟩ := List.length_eq_two.1 (show s.shifts.val.length = 2 by simp)
    rw [q]; simp [le_one]
  rw [e2, e6, e16, e26, e9, head_of e4, hh, bl, deref_val, deref_val, c1, c3, ← ip_toList] at hy
  simp only [to_slice_val, sh, hm.salt, List.nil_append] at hy
  exact hy

theorem key_opening_spec' {su S pairs} (hu : SetupIs su S pairs) (c : Slice U8) (hc : c.length < 2 ^ 30) (d : Digest) (x : Bytes)
    (hd : Padded d x ∧ x.length = S.hash) (binding : Digest) (U : Upsilon) (hU : RowWords U) (t : Fours) (ht : Words t.val) :
    keyblock.opening su c d binding U t ⦃ r => After r.x "glaze-joined/key-proof" (keyOpening (bytes c.val) x (bytes binding.val) (rowsOf U) (fourOf t)) ⦄ := by
  unfold keyblock.opening keyblock.opening_loop
  have hh := hu.p.hash
  have hb : su.p.digest.val ≤ d.to_slice.length := by
    have := congrArg List.length hd.1
    simp [zeros] at this ⊢; omega
  step as ⟨s0, e⟩
  step with transcript_new s0 "glaze-joined/key-proof" (by rw [e]; decide) (by decide) (by rw [e]; simp) as ⟨t0, h0⟩
  step as ⟨s1, e⟩
  step with tag_bytes t0 s1 c "context" h0 (by rw [e]; decide) (by rw [e]; simp) (by omega) as ⟨t1, h1⟩
  step as ⟨s2, e⟩
  step as ⟨s3, e3, n3⟩
  step with tag_bytes t1 s2 s3 "block" h1 (by rw [e]; decide) (by rw [e]; simp) (by simp at hb; omega) as ⟨t2, h2⟩
  step as ⟨s4, e⟩
  step as ⟨s5, e5⟩
  step with tag_bytes t2 s4 s5 "binding" h2 (by rw [e]; decide) (by rw [e]; simp) (by rw [e5]; simp) as ⟨t3, h3⟩
  rw [head_of e3, hh, ← hd.2, used_padded hd.1, e5, to_slice_val, List.nil_append] at h3
  let I (k : ℕ) (y : glaze_proof.hash.Transcript) := After y.x "glaze-joined/key-proof" (tagged "context" (bytes c.val) ++ tagged "block" x ++
    tagged "binding" (bytes binding.val) ++ (List.range k).flatMap fun j => taggedF "upsilon" (rowsOf U)[j]!)
  refine spec_bind (index_loop _ I (I 4) _ _ _ (by simp) (by simpa only [I, show (0#usize).val = 0 from rfl, List.range_zero, List.flatMap_nil, List.append_nil] using h3) ?_ ?_) fun t4 h4 => ?_
  · intro j it it' y hj e h
    have hj : j.val < 4 := hj
    simp only [keyblock.opening_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨a3, e3⟩
    step as ⟨s3, e4⟩
    step with tag_fps y s s3 _ "upsilon" h (by rw [hs]; decide) (by rw [hs]; simp) (by rw [e4, to_slice_val, e3]; exact row_holds hU _) as ⟨t2, h2⟩
    refine ⟨t2, rfl, ?_⟩
    simpa only [I, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using h2
  · intro it it' y e h
    simp only [keyblock.opening_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, h⟩
  step as ⟨s6, e⟩
  step as ⟨s7, e7⟩
  exact tag_fps t4 s6 s7 _ "tie" h4 (by rw [e]; decide) (by rw [e]; simp) (by rw [e7, to_slice_val]; exact holds_four ht)

end Refine.GlazeJoined.Rel
