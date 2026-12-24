import Refine.GlazeJoined.Proof.Relation.Verify
/-! # The verifier of a key block -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument
attribute [local irreducible] Glaze.Runs

theorem padded_eq {a d : Digest} {x y : Bytes} (ha : Padded a x) (hd : Padded d y) (l : x.length = y.length) : a = d ↔ x = y := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← used_padded ha, ← used_padded hd, e, l]
  · exact (Array.eq_iff _ _).2 (bytes_injective (by rw [ha, hd, e]))
theorem digest_length (H S ctx root test) : (blockDigest H S ctx root test).length = S.hash := read_length ..
variable (w64 : Words64) {l L} (h : LayoutIs l L) (ctx : Std.Array U8 70#usize) (d binding : Digest) (U : Upsilon) (hU : RowWords U) (t : Fours) (ht : Words t.val)
  (π : Slice U8)
include w64 h
/-- The steps up to the test of the digest. -/
theorem key_front {β : Type} {o : Option β} {R : Bool → β → Prop} (hl : (bytes π.val).length = L.keyProof)
    (k : ∀ su root test r a, SetupIs su L.key keyPairs → su.p = l.key →
      let x := readB (bytes π.val) L.key.hash (some 0); let y := readF (bytes π.val) (L.key.tests * L.key.span) x.2
      Padded root x.1 ∧ x.1.length = L.key.hash → Holds test.val y.1 ∧ y.1.length = L.key.tests * L.key.span → At (bytes π.val) r y.2 →
      Padded a (blockDigest cshake L.key (bytes ctx.val) x.1 y.1) → Runs (if a ≠ d then ok false else do
        let tr ← keyblock.opening su ctx.to_slice d binding U t
        let i3 ← keyblock.end l
        let offsets ← alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone glaze_proof.field.Fp.ZERO i3
        let v ← keyblock.sums su U t tr
        let (o, r3) ← argument.check su ctx.to_slice root (alloc.vec.Vec.deref test) offsets.deref v.deref tr r
        match o with
        | none => ok false
        | some nodes =>
          let i4 ← su.p.most_nodes
          let i5 ← i4 - nodes
          let i6 ← i5 * su.p.digest
          let (s7, i7, b1, padding) ← keyblock.verify_loop ⟨0#usize, i6⟩ r3 0#u64
          if padding = 0#u64 then do
            let (b2, _) ← glaze_proof.pack.Reader.end ⟨s7, i7, b1⟩
            ok b2
          else ok false) o R) : Runs (keyblock.verify l ctx d binding U t π) o R := by
  unfold keyblock.verify
  have hB : (bytes π.val).length < 2 ^ 32 := hl ▸ (most_small h.known).2
  obtain ⟨b1, b2, -⟩ := span_le h.fine.2
  refine Glaze.Runs.step (spec_mono (key_proof_spec h) fun n hn => ?_)
  rw [if_neg (by simp at hl; simp; scalar_tac)]
  refine Glaze.Runs.step (spec_mono (key_setup h) fun su ⟨hu, ep⟩ => ?_)
  simp only [glaze_proof.pack.Reader.new, glaze_proof.pcs.Shape.test_len, lift, bind_tc_ok, bind_assoc_eq, array_ne, decide_eq_true_eq]
  have hh := hu.p.hash
  refine Glaze.Runs.step (spec_mono (soft_digest w64 hB ⟨π, 0#usize, true⟩ (s := some 0) ⟨rfl, rfl, rfl, Nat.zero_le _⟩ su.p.digest (by omega)) ?_)
  rintro ⟨root, r1⟩ ⟨a1, a2, a3⟩
  rw [hh] at a1 a2 a3
  have sp : su.shape.nc.val + su.shape.queries.val = L.key.span := by rw [hu.shape.nc, hu.shape.queries]; rfl
  have et := hu.shape.eta
  have big := @usize_big
  have : L.key.span ≤ 4096 := by rcases h.known with rfl | rfl <;> decide
  refine Glaze.Runs.step ?_
  step as ⟨i, hi⟩
  have : su.shape.eta.val * i.val ≤ 4096 := by rwa [et, hi, sp]
  refine Glaze.Runs.step ?_
  step as ⟨i2, h2⟩
  refine Glaze.Runs.step (spec_mono (soft_fps w64 hB r1 a3 i2) ?_)
  rintro ⟨test, r2⟩ ⟨c1, -, c3⟩
  rw [h2, et, hi, sp] at c1 c3
  refine Glaze.Runs.step (spec_mono (block_digest_spec hu.fine hu.p ctx.to_slice (by simp) root _ ⟨a1, a2⟩ test.deref _ (by rw [deref_val]; exact c1)) fun a ha => ?_)
  rw [to_slice_val] at ha
  exact k su root test r2 a hu ep ⟨a1, a2⟩ ⟨c1, readF_length ..⟩ c3 ha
theorem key_long (hl : (bytes π.val).length ≠ L.keyProof) : keyblock.verify l ctx d binding U t π = ok false := by
  unfold keyblock.verify
  obtain ⟨n, e, hn⟩ := spec_imp_exists (key_proof_spec h)
  simp only [e, bind_tc_ok]
  rw [if_pos (by simp at hl; simp; scalar_tac)]
theorem key_tail (hd : ∀ x, x.length = L.key.hash → ¬ Padded d x) : keyblock.verify l ctx d binding U t π = ok false := by
  by_cases hl : (bytes π.val).length = L.keyProof
  swap
  · exact key_long w64 h ctx d binding U t π hl
  have := key_front w64 h ctx d binding U t π (o := some ()) (R := fun b _ => b = false) hl fun su root test r a _ _ _ _ _ ha => by
    rw [if_pos fun e => hd _ (digest_length ..) (e ▸ ha)]
    exact Glaze.Runs.ok rfl
  unfold Glaze.Runs at this
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this
  exact e
omit h in
theorem padding_spec {B : Bytes} (hB : B.length < 2 ^ 32) {s} (r : glaze_proof.pack.Reader) (hr : At B r s) (n : Usize) :
    keyblock.verify_loop ⟨0#usize, n⟩ r 0#u64 ⦃ y => (y.2.2.2 = 0#u64 ↔ ∀ x ∈ (readB B n.val s).1, x = 0) ∧ At B ⟨y.1, y.2.1, y.2.2.1⟩ (readB B n.val s).2 ⦄ := by
  unfold keyblock.verify_loop readB
  refine soft_loop (fun x => keyblock.verify_loop.body x.1 x.2.1 x.2.2) _ (fun (p : U64) xs => p = 0#u64 ↔ ∀ x ∈ xs, x = 0) n r _ s hr (by simp) ?_ ?_
  · intro k it it' r p s xs _ e hr _ q
    simp only [keyblock.verify_loop.body, e, bind_tc_ok, lift]
    obtain ⟨⟨x, r'⟩, e1, -, g, -⟩ := spec_imp_exists (soft_bits w64 hB r hr 8#u32 (by decide))
    have g2 := soft_octet w64 hB r hr
    rw [e1, spec_ok] at g2
    obtain ⟨g1, g2⟩ := g2
    simp only [e1, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨r', _, rfl, g2, ?_⟩
    have g : x.val < 2 ^ 8 := g
    have z : (soft (octet B) 0 s).1 = 0 ↔ x.val = 0 := by
      rw [← g1, Fin.ext_iff, byte_val, UScalar.cast_val_eq, Nat.mod_eq_of_lt (b := 2 ^ UScalarTy.U8.numBits) g]; rfl
    rw [List.forall_mem_append, ← q, List.forall_mem_singleton, z, UScalar.eq_equiv, UScalar.eq_equiv, UScalar.val_or]
    exact Nat.or_eq_zero_iff
  · intro it it' r v e
    simp only [keyblock.verify_loop.body, e, bind_tc_ok]; rfl
include hU ht in
theorem key_runs (x : Bytes) (hd : Padded d x) (hx : x.length = L.key.hash) : Runs (keyblock.verify l ctx d binding U t π)
    (verifyKey cshake L (bytes ctx.val) x (bytes binding.val) (rowsOf U) (fourOf t) (bytes π.val)) (· = ·) := by
  unfold verifyKey
  by_cases hl : (bytes π.val).length = L.keyProof
  swap
  · rw [key_long w64 h ctx d binding U t π hl, if_pos hl]; exact Glaze.Runs.ok rfl
  have hB : (bytes π.val).length < 2 ^ 32 := hl ▸ (most_small h.known).2
  rw [if_neg (not_not.2 hl), show (do pure (← readB (bytes π.val) L.key.hash, ← readF (bytes π.val) (L.key.tests * L.key.span)) : Soft _) (some 0) =
    (((readB (bytes π.val) L.key.hash (some 0)).1, (readF (bytes π.val) (L.key.tests * L.key.span) (readB (bytes π.val) L.key.hash (some 0)).2).1),
      (readF (bytes π.val) (L.key.tests * L.key.span) (readB (bytes π.val) L.key.hash (some 0)).2).2) from rfl]
  refine key_front w64 h ctx d binding U t π hl fun su root test r a hu ep => ?_
  intro y z a1 c1 hr ha
  dsimp only
  have same := padded_eq ha hd (by rw [digest_length, hx])
  by_cases e : a = d
  swap
  · rw [if_pos e, if_pos (mt same.2 e)]; exact Glaze.Runs.ok rfl
  rw [if_neg (not_not.2 e), if_neg (not_not.2 (same.1 e))]
  have rk := (rows_of h).2.2.1
  refine Glaze.Runs.step (spec_mono (key_opening_spec hu ctx.to_slice (by simp) d x ⟨hd, hx⟩ binding U hU t ht) fun tr h1 => ?_)
  rw [to_slice_val] at h1
  refine Glaze.Runs.step (spec_mono (key_end_spec h) fun n hn => ?_)
  refine Glaze.Runs.step (spec_mono (zeros_spec n) fun off ho => ?_)
  refine Glaze.Runs.bind (key_sums_runs w64 hu rk U hU t ht tr h1) fun sums γ _ hγ => ?_
  have ck := check_runs w64 hu ctx.to_slice (by simp) root _ a1 test.deref off.deref _ ⟨by rw [deref_val]; exact c1.1, c1.2⟩ 0
    (by rw [hn] at ho; rw [deref_val, rk]; exact ho) sums.deref γ (by rw [deref_val]; exact hγ) tr h1 hB r hr
  rw [to_slice_val] at ck
  refine Glaze.Runs.bind ck ?_
  rintro ⟨o, r1⟩ u - ⟨e1, e2⟩
  cases u with
  | none =>
    obtain rfl : o = none := by simpa using e1
    exact Glaze.Runs.ok (by simp)
  | some u =>
    obtain ⟨k, rfl, ek⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨g1, g2⟩ := e2 u rfl
    obtain ⟨-, b2, b3⟩ := span_le h.fine.2
    have hh := hu.p.hash
    have big := @usize_big
    refine Glaze.Runs.some ?_
    simp only [uncurry_apply_pair]
    step with most_nodes_spec hu.fine hu.p as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have : i5.val * su.p.digest.val ≤ 1024 * 64 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i6, h6⟩
    step with padding_spec w64 hB r1 g1 i6 as ⟨s7, i7, b1, pad, p1, p2⟩
    rw [h6, h5, h4, hh, ek] at p1 p2
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    split
    · step with soft_end w64 hB _ p2 as ⟨b, _, hb⟩
      rw [Bool.eq_iff_iff, hb, decide_eq_true_eq]
      exact ⟨fun q => ⟨p1.1 ‹_›, q⟩, fun q => q.2⟩
    · exact (spec_ok _).2 (decide_eq_false fun q => ‹¬ _› (p1.2 q.1)).symm

end Refine.GlazeJoined.Rel
