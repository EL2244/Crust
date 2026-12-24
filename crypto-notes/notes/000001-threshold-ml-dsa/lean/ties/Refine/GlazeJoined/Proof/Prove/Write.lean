import Refine.GlazeJoined.Proof.Prove.Trials
import Refine.GlazeJoined.Proof.Prove.Close
/-! # The entries that a proof sends, and its last steps -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

attribute [local irreducible] leafPlaces laterPlaces combinations finish laws
open Fips204 (integerToBits bytesToBits bitsToBytes)
theorem padded_head {d : Digest} {x : Bytes} (h : Padded d x) {n : Usize} (hn : x.length = n.val) (hl : n.val ≤ 64) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨n⟩ d.to_slice ⦃ s => bytes s.val = x ∧ s.length = n.val ⦄ := by
  step as ⟨s, e, l⟩
  refine ⟨?_, l⟩
  rw [Glaze.Argument.head_of (d := d) (n := n.val) (by simpa using e), used, h, List.take_left' hn]
theorem zero_of {x : U64} (h : ¬ (x != 0#u64) = true) : x.val = 0 := by
  simpa using h
theorem bits_len (x n : ℕ) : (integerToBits x n).length = n := by simp [integerToBits]
theorem bitsF_len (V : List F) : (bitsF V).length = 44 * V.length := by
  induction V with
  | nil => rfl
  | cons a V ih => rw [bitsF, List.flatMap_cons, List.length_append, bits_len, ← bitsF, ih, List.length_cons]; omega
theorem octets_len (b : Bytes) : (bytesToBits b).length = 8 * b.length := by
  induction b with
  | nil => rw [bytesToBits]; rfl
  | cons a b ih => rw [bytesToBits, List.flatMap_cons, List.length_append, bits_len, ← bytesToBits, ih, List.length_cons]; omega
theorem flat_len {α : Type} (l : List α) (g : α → ℕ) (n : ℕ) : (l.flatMap fun x => integerToBits (g x) n).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, bits_len, ih, List.length_cons]; ring
theorem sent_len (m : Sent) : m.bits.length = 8 * m.root.length + 44 * m.test.length + 44 * m.leaf.length + 8 * m.salt.length + 44 * m.masked.length +
    26 * m.z.length + 44 * m.later.length + m.flips.length := by
  simp only [Sent.bits, List.length_append, octets_len, bitsF_len, flat_len, List.length_map]
theorem sizes_facts {l L} (h : LayoutIs l L) : L.block.hash ≤ 64 ∧ L.key.hash ≤ 64 ∧ L.block.tests * L.block.span ≤ 2000 ∧ L.key.tests * L.key.span ≤ 2000 ∧
    L.block.fixedBits + 8 * (L.block.mostNodes * L.block.hash) ≤ 2 ^ 20 ∧ L.key.fixedBits + 8 * (L.key.mostNodes * L.key.hash) ≤ 2 ^ 20 := by
  rcases h.known with rfl | rfl <;> decide

theorem write_spec {l L} (h : LayoutIs l L) {m ctx M} (hm : SentIs m L ctx M) (hz : ∀ v ∈ M.z, |v| < 2 ^ 25) :
    relation.write l m ⦃ w => Wrote w M.bits ∧ M.bits.length < 2 ^ 30 ⦄ := by
  have t := test_facts h; have u := sizes_facts h; have P := places
  have ls : M.salt.length = 32 := by rw [← hm.salt]; simp
  have len := sent_len M
  rw [hm.root.2, hm.test.2, hm.leaf.2, ls, hm.masked.2, hm.z.2.1, hm.later.2, hm.flips.2.1] at len
  unfold relation.write relation.write_entries
  simp only [lift, bind_tc_ok]
  step with most_proof_spec h as ⟨n, _⟩
  step with writer_new n as ⟨w0, h0⟩
  step with padded_head hm.root.1 (hm.root.2.trans h.block.hash.symm) (h.block.hash ▸ u.1) as ⟨s, es, ls'⟩
  step with writer_bytes w0 h0 s (by rw [ls', h.block.hash]; simp; omega) as ⟨w1, h1⟩
  rw [es, List.nil_append] at h1
  step with writer_fps w1 h1 _ M.test (by rw [deref_val]; exact hm.test.1) (by rw [octets_len, hm.root.2, hm.test.2]; omega) as ⟨w2, h2⟩
  step with writer_fps w2 h2 _ M.leaf (by rw [deref_val]; exact hm.leaf.1) (by
    simp only [List.length_append, octets_len, bitsF_len, hm.root.2, hm.test.2, hm.leaf.2]; omega) as ⟨w3, h3⟩
  step with writer_bytes w3 h3 m.salt.to_slice (by
    simp only [List.length_append, octets_len, bitsF_len, hm.root.2, hm.test.2, hm.leaf.2, Slice.length, to_slice_val, m.salt.property]; scalar_tac) as ⟨w4, h4⟩
  rw [to_slice_val, hm.salt] at h4
  step with writer_fps w4 h4 _ M.masked (by rw [deref_val]; exact hm.masked.1) (by
    simp only [List.length_append, octets_len, bitsF_len, hm.root.2, hm.test.2, hm.leaf.2, ls, hm.masked.2]; omega) as ⟨w5, h5⟩
  obtain ⟨B, eB, lB⟩ : ∃ B, B = bytesToBits M.root ++ bitsF M.test ++ bitsF M.leaf ++ bytesToBits M.salt ++ bitsF M.masked ∧ B.length < 2 ^ 20 :=
    ⟨_, rfl, by simp only [List.length_append, octets_len, bitsF_len, hm.root.2, hm.test.2, hm.leaf.2, ls, hm.masked.2]; omega⟩
  rw [← eB] at h5
  have lz : m.z.val.length = M.z.length := by rw [← hm.z.1]; simp
  have z : relation.write_entries_loop0 ⟨0#usize, m.z.len⟩ l m.z w5 ⦃ w => Wrote w (B ++ M.z.flatMap fun x => integerToBits (x + 2 ^ 25).toNat 26) ⦄ := by
    have zb : l.test.z_bits.val = 26 := h.test.2.2.2.1
    unfold relation.write_entries_loop0
    refine index_loop _ (fun k w => Wrote w (B ++ (M.z.take k).flatMap fun x => integerToBits (x + 2 ^ 25).toNat 26)) _ _ _ _ (by simp) (by simpa using h5) ?_ ?_
    · intro j it it' w hj e a
      have hj : j.val < m.z.val.length := by simpa using hj
      simp only [relation.write_entries_loop0.body, e, lift, bind_tc_ok]
      step as ⟨x, ex⟩
      have vx : M.z[j.val]'(by omega) = x.val := by simp [← hm.z.1, ints, ex]
      have bx := abs_lt.1 (vx ▸ hz _ (List.getElem_mem (by omega)))
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have v2 : i2.val = 2 ^ 25 := by rw [e2, e1, zb, shl64 _ _ (by simp)]; simp
      step as ⟨i4, e4⟩
      have v4 : i4.val = 2 ^ 26 := by rw [e4, zb]; simp [U64.size, U64.numBits]
      step as ⟨i5, e5⟩
      have s := add64 x i2 (by rw [abs_lt]; omega)
      have c := hcastU (core.num.I64.wrapping_add x i2) (by omega)
      have v6 : (IScalar.hcast .U64 (core.num.I64.wrapping_add x i2) &&& i5).val = (x.val + 2 ^ 25).toNat := by
        rw [and_low (k := 26) (by omega)]; omega
      step with writer_bits w a _ l.test.z_bits (by omega) (by rw [v6, zb]; omega) (by
        rw [List.length_append, flat_len, List.length_take]; have := hm.z.2.1; omega) as ⟨w', hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [zb] at hw
      rwa [take_succ' _ _ (by omega), List.flatMap_append, List.flatMap_singleton, vx, ← List.append_assoc, ← v6]
    · intro it it' w e a
      simp only [relation.write_entries_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lz])] at a⟩
  step with z as ⟨w6, h6⟩
  step with writer_fps w6 h6 _ M.later (by rw [deref_val]; exact hm.later.1) (by
    rw [List.length_append, flat_len, hm.z.2.1, hm.later.2]; omega) as ⟨w7, h7⟩
  obtain ⟨B', eB', lB'⟩ : ∃ B', B' = B ++ (M.z.flatMap fun x => integerToBits (x + 2 ^ 25).toNat 26) ++ bitsF M.later ∧ B'.length < 2 ^ 21 :=
    ⟨_, rfl, by simp only [List.length_append, flat_len, bitsF_len, hm.z.2.1, hm.later.2]; omega⟩
  rw [← eB'] at h7
  have lf : m.flips.val.length = 215 := by rw [← hm.flips.2.1, ← hm.flips.1]; simp [nats]
  unfold relation.write_entries_loop1
  refine index_loop _ (fun k w => Wrote w (B' ++ (M.flips.take k).map (decide <| · = 1))) _ _ _ _ (by simp) (by simpa using h7) ?_ ?_
  · intro j it it' w hj e a
    simp only [relation.write_entries_loop1.body, e, lift, bind_tc_ok]
    step as ⟨x, ex⟩
    have lM := hm.flips.2.1
    have vx : M.flips[j.val]'(by omega) = x.val := by simp [← hm.flips.1, nats, ex]
    have bx := vx ▸ hm.flips.2.2 _ (List.getElem_mem (show j.val < _ by omega))
    have c : (UScalar.cast .U64 x).val = x.val := by simp
    step with writer_bits w a (UScalar.cast .U64 x) 1#u32 (by decide) (by rw [c]; show _ < 2; omega) (by simp; omega) as ⟨w', hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ' _ _ (by omega), List.map_append, vx, ← List.append_assoc]
    rw [c] at hw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 bx with z | z <;> rw [z] at hw ⊢ <;> rw [integerToBits] at hw <;> exact hw
  · intro it it' w e a
    simp only [relation.write_entries_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [List.take_of_length_le (by rw [hm.flips.2.1]; omega), eB', eB] at a
    exact a

theorem less_congr {W W' g : ℕ → F} {P : List ℕ} (h : ∀ p ∈ P, W p = W' p) : less W g P = less W' g P := List.map_congr_left fun p m => by rw [h p m]
theorem open_leaf_spec {b L} (h : BlockOk b L) (c : argument.Committed) {y} (hc : HeldIs c L.block y) (mask w : Slice Fp) {g W} (hm : Has mask.val 833 g)
    (hw : Agrees L w.val W) (salt : Std.Array U8 32#usize) : relation.open_leaf b c mask w salt ⦃ m => m.later.val = [] ∧ m.flips.val = [] ∧
      HeadIs m L (blockOf b).context ⟨y.root, y.test, less W g leafPlaces, bytes salt.val, [], [], [], []⟩ ⦄ := by
  obtain ⟨g', k1, k2, -⟩ := hw
  have P := places
  unfold relation.open_leaf relation.open_leaf_loop argument.Committed.root argument.Committed.test
  simp only [lift, bind_tc_ok, ct.open, ct.open_slice]
  refine spec_bind (less_loop leafPlaces relation.leaf_place relation.LEAF ⟨by rw [leaf_len]; omega, by omega⟩ (fun i hi => leaf_place_spec i (by omega)) mask w hm k1
    id (fun _ v => v) (fun _ _ => rfl) (fun _ _ _ => rfl) id (fun x => relation.open_leaf_loop.body mask w x.1 x.2) (fun _ _ => rfl)
    (alloc.vec.Vec.with_capacity Fp relation.LEAF) ⟨with_capacity_val _, rfl⟩) ?_
  rintro _ ⟨v, rfl, hv⟩
  step with to_vec_any _ clone_fp as ⟨t, et⟩
  have ht : Holds t.val y.test := by rw [et, deref_val]; exact hc.test.1
  step with block_digest_spec h.1.fine.1 h.1.block b.context.to_slice (by simp) c.batch.root y.root hc.root _ y.test (by rw [deref_val]; exact ht) as ⟨d, hd⟩
  exact ⟨rfl, rfl, hc.root, ⟨ht, hc.test.2⟩, by simpa [blockOf] using hd, ⟨less_congr k2 ▸ hv, by simp [less, leaf_len]⟩, rfl⟩

theorem conclude_runs (w64 : Words64) {s L su} (hs : InputOk s L) (hf : (input s).Formed) (hu : SetupIs su L.block L.pairs) (c) {y} (hc : HeldIs c L.block y)
    (mask w : Slice Fp) {g W} (hm : Has mask.val 833 g) (hw : Agrees L w.val W) (m) {M} (h0 : m.later.val = [] ∧ m.flips.val = [])
    (hh : HeadIs m L (input s).context M) (t) (ht : After t.x "glaze-joined/proof" (opening cshake L (input s) M)) (k) {K} (hk : KeptIs L k K) :
    let M' : Sent := { M with masked := K.2.1, z := K.2.2, later := less W g laterPlaces
                              flips := (List.range' L.bits 215).map fun p => ((W p).val + (g p).val) % 2 }
    Runs (relation.conclude su s c mask w m t k) (do
      let γ ← combinations cshake L.block (laws L (input s) K.1 M') "glaze-joined/proof" (closing cshake L (input s) M')
      let rest ← finish cshake L.block (input s).context L.pairs y M'.offsets γ "glaze-joined/proof" (closing cshake L (input s) M')
      pure (rest.elim (.error .tries) fun u => .ok (bitsToBytes (M'.bits ++ u)))) fun r z => made r = z := by
  intro M'
  obtain ⟨g', k1, -, k3, k4⟩ := hw
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hk
  have P := places; have tf := test_facts hs.1; have sf := sizes_facts hs.1
  have after : relation.after_test s.numbers.layout mask w { m with masked := k.masked, z := k.z } t ⦃ t' m' =>
      SentIs m' L (input s).context M' ∧ After t'.x "glaze-joined/proof" (closing cshake L (input s) M') ⦄ := by
    unfold relation.after_test relation.after_test_loop0
    step with bits_at_spec hs.1 as ⟨n, en⟩
    refine spec_bind (less_loop laterPlaces relation.later_place relation.LATER ⟨by rw [later_len]; omega, by omega⟩ (fun i hi => later_place_spec i (by omega))
      mask w hm k1 relation.Sent.later (fun m v => { m with later := v }) (fun _ _ => rfl) (fun _ _ _ => rfl) id
      (fun x => relation.after_test_loop0.body mask w x.1 x.2) (fun _ _ => rfl) { m with masked := k.masked, z := k.z } ⟨h0.1, rfl⟩) ?_
    rintro _ ⟨v, rfl, hv⟩
    refine spec_bind (flips_loop mask w hm k1 { m with masked := k.masked, z := k.z, later := v } h0.2 n (by omega)) ?_
    rintro _ ⟨u, rfl, hu'⟩
    have S : SentIs { m with masked := k.masked, z := k.z, later := v, flips := u } L (input s).context M' :=
      ⟨⟨hh.root, hh.test, hh.block, hh.leaf, hh.salt⟩, ⟨a3, a4⟩, ⟨a5, a6, fun x hx => (a7 x hx).trans (by decide)⟩,
        ⟨by rw [less_congr k3] at hv; exact hv, by simp [M', less, later_len]⟩, by
          refine ⟨?_, by simp [M'], fun x hx => ?_⟩
          · rw [hu', en]
            show _ = (List.range' L.bits 215).map fun p => ((W p).val + (g p).val) % 2
            refine List.map_congr_left fun p hp => ?_
            have := List.mem_range'_1.1 hp
            rw [← Nat.add_sub_cancel' this.1, k4 _ (by omega)]
          · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; omega⟩
    step with with_mask_spec t ht (alloc.vec.Vec.deref k.masked) _ (by rw [deref_val]; exact a3) as ⟨t1, _, h1, _⟩
    step with absorb_later_spec t1 h1 S as ⟨t2, h2⟩
    exact ⟨S, h2⟩
  unfold relation.conclude
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine step₂ ?_
  step with after as ⟨t1, m1, S, h1⟩
  refine Runs.step ?_
  step with write_spec hs.1 S (fun v m => (a7 v m).trans_lt (by decide)) as ⟨out, o1, o2⟩
  refine Runs.step ?_
  step with offsets_spec hs.1 S as ⟨z, hz⟩
  refine Runs.bind (a1 ▸ deref_val k.g ▸ sums_runs w64 hs hf hu (alloc.vec.Vec.deref k.g) (by rw [← a2, ← a1]; simp) S t1 h1) ?_
  intro sums γ _ hγ
  have run := finish_runs w64 hu s.context.to_slice (by simp) c y hc (alloc.vec.Vec.deref z.val) _ (by rw [deref_val]; exact hz)
    (alloc.vec.Vec.deref sums) γ (by rw [deref_val]; exact hγ) t1 h1 out _ ⟨o1, o2⟩
  rw [to_slice_val] at run
  refine Runs.bind (run.also fun r e => show ∀ u, r = some u → u.length ≤ 2 ^ 20 from fun u eu => by
    have := finish_length hs.1.fine.1 (eu ▸ e); omega) ?_
  rintro ⟨b, out1⟩ r - ⟨⟨r1, r2⟩, r3⟩
  simp only [uncurry_apply_pair]
  refine Runs.some ?_
  cases r with
  | none => rw [if_neg (by simpa using r1)]; exact (spec_ok _).2 rfl
  | some u =>
    rw [if_pos (by simpa using r1)]
    step with writer_finish out1 (r2 u rfl) (by have := r3 u rfl; rw [List.length_append]; omega) as ⟨v, ev, _⟩
    exact congrArg Except.ok ev

end Refine.GlazeJoined.Prover
