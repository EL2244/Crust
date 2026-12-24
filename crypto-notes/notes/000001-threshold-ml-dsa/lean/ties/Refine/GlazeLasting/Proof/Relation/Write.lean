import Refine.GlazeLasting.Proof.Relation.Trials
import Refine.GlazeLasting.Proof.Relation.Witness
import Refine.GlazeLasting.Proof.Relation.Sums
import Refine.GlazeLasting.Proof.Relation.Offsets
/-! # The entries that a proof sends -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval many sample)
open glaze_proof.field (Fp)
open Rust.Scalar
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs leafEntries laterEntries
open Fips204 (integerToBits bytesToBits bitsToBytes)

variable {W L : ℕ} {S : Sizes W L}
theorem entry_len {m ctx M} (hm : Rel.SentIs m S ctx M) : (entryBits M).length = 22839 := by
  have ls : M.salt.length = 32 := by rw [← hm.salt]; simp
  simp only [entryBits, List.length_append, octets_len, bitsF_len, flat_len, List.length_map, hm.leaf.2, ls, hm.masked.2, hm.z.2.1, hm.later.2, hm.flips.2.1]
theorem write_entries_spec {m ctx M} (hm : Rel.SentIs m S ctx M) (hz : ∀ v ∈ M.z, |v| < 2 ^ 25) (w2) {b : List Bool} (h2 : Wrote w2 b) (lb : b.length < 2 ^ 19) :
    relation.write_entries m w2 ⦃ w => Wrote w (b ++ entryBits M) ⦄ := by
  have ls : M.salt.length = 32 := by rw [← hm.salt]; simp
  unfold relation.write_entries
  simp only [lift, bind_tc_ok, bits_eq]
  step with writer_fps w2 h2 _ M.leaf (by rw [deref_val]; exact hm.leaf.1) (by rw [hm.leaf.2]; omega) as ⟨w3, h3⟩
  step with writer_bytes w3 h3 m.salt.to_slice (by
    simp only [List.length_append, bitsF_len, hm.leaf.2, Slice.length, to_slice_val, m.salt.property]; scalar_tac) as ⟨w4, h4⟩
  rw [to_slice_val, hm.salt] at h4
  step with writer_fps w4 h4 _ M.masked (by rw [deref_val]; exact hm.masked.1) (by
    simp only [List.length_append, octets_len, bitsF_len, hm.leaf.2, ls, hm.masked.2]; omega) as ⟨w5, h5⟩
  obtain ⟨B, eB, lB⟩ : ∃ B, B = b ++ bitsF M.leaf ++ bytesToBits M.salt ++ bitsF M.masked ∧ B.length < 2 ^ 20 :=
    ⟨_, rfl, by simp only [List.length_append, octets_len, bitsF_len, hm.leaf.2, ls, hm.masked.2]; omega⟩
  rw [← eB] at h5
  have lz : m.z.val.length = M.z.length := by rw [← hm.z.1]; simp
  have z : relation.write_entries_loop0 ⟨0#usize, m.z.len⟩ m.z w5 ⦃ w => Wrote w (B ++ M.z.flatMap fun x => integerToBits (x + 2 ^ 25).toNat 26) ⦄ := by
    have zb := Rel.test_rows.2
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
      step with writer_bits w a _ relation.TEST.z_bits (by omega) (by rw [v6, zb]; omega) (by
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
  obtain ⟨B', eB', lB'⟩ : ∃ B', B' = B ++ (M.z.flatMap fun x => integerToBits (x + 2 ^ 25).toNat 26) ++ bitsF M.later ∧ B'.length < 2 ^ 22 :=
    ⟨_, rfl, by simp only [List.length_append, flat_len, bitsF_len, hm.z.2.1, hm.later.2]; omega⟩
  rw [← eB'] at h7
  have lf : m.flips.val.length = 215 := by rw [← hm.flips.2.1, ← hm.flips.1]; simp [nats]
  unfold relation.write_entries_loop1
  refine index_loop _ (fun k w => Wrote w (B' ++ (M.flips.take k).map (decide <| · = 1))) _ _ _ _ (by simp) (by simpa using h7) ?_ ?_
  · intro j it it' w hj e a
    have hj : j.val < 215 := hj
    simp only [relation.write_entries_loop1.body, e, lift, bind_tc_ok]
    step as ⟨x, ex⟩
    have lM := hm.flips.2.1
    have vx : M.flips[j.val]'(by omega) = x.val := by simp [← hm.flips.1, nats, ex]
    have bx := vx ▸ hm.flips.2.2 _ (List.getElem_mem (show j.val < _ by omega))
    have c : (UScalar.cast .U64 x).val = x.val := by simp
    step with writer_bits w a (UScalar.cast .U64 x) 1#u32 (by decide) (by rw [c]; show _ < 2; omega) (by simp; omega) as ⟨w', hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ' _ _ (by omega), List.map_append, vx, ← List.append_assoc]
    rw [c, Fips204.integerToBits_form] at hw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 bx with z | z <;> rw [z] at hw ⊢ <;> exact hw
  · intro it it' w e a
    simp only [relation.write_entries_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by rw [hm.flips.2.1]; rfl), eB', eB] at a
    simpa only [entryBits, List.append_assoc] using a

/-- The witness, once form and ranges have passed. -/
theorem tested_spec {p} (h : Rel.Lay p S) {s} (hs : InputOk s) (b : relation.Block) (cap : Slice U8) (x) (hx : LeafOk x) (r : I64) :
    relation.tested p s b cap x r ⦃ o =>
      if ¬ (input s).Formed ∨ (input s).context ≠ (blockOf b).context ∨ (bytes cap.val).length ≠ 2 ^ (L - 5) * 48 then o = .Err .Form else
      match witness (blockOf b) (input s) (leafOf x) r.val with
      | none => o = .Err .Witness
      | some V => ∃ w, o = .Ok w ∧ Agrees w.val.val V ∧ Glaze.sq (ints x.a.val) ≤ 4101 ^ 2 ⦄ := by
  unfold relation.tested
  step with Rel.well_formed_spec' s as ⟨k, ek⟩
  split
  swap; · exact (spec_ok _).2 (by rw [if_pos (.inl fun c => ‹¬ _› (ek.2 c))])
  have hf := ek.1 ‹_›
  have c : s.context = b.context ↔ (input s).context = (blockOf b).context :=
    ⟨fun e => by simp only [input, blockOf, e], fun e => Aeneas.Std.Array.ext _ _ (bytes_inj.1 e)⟩
  rw [array_ne, bind_tc_ok]
  by_cases d : s.context = b.context
  swap; · rw [if_pos (decide_eq_true d)]; exact (spec_ok _).2 (by rw [if_pos (.inr (.inl fun e => d (c.2 e)))])
  have ec := c.1 d
  rw [if_neg (by simp [d])]
  refine spec_bind h.cap fun n en => ?_
  split
  · exact (spec_ok _).2 (by rw [if_pos (.inr (.inr (by rw [bytes_length, ← en]; scalar_tac)))])
  have nf : ¬ (¬ (input s).Formed ∨ (input s).context ≠ (blockOf b).context ∨ (bytes cap.val).length ≠ 2 ^ (L - 5) * 48) := by
    rw [bytes_length, ← en]; simp only [hf, ec]; scalar_tac
  simp only [if_neg nf, witness_eq]
  step with witness_spec hs hf b x hx r as ⟨w, off, o1, o2⟩
  simp only [ct.open, bind_tc_ok]
  split
  · rw [if_neg fun c => by have := o1.2 c; scalar_tac]; exact (spec_ok _).2 rfl
  have z : off.val = 0 := zero_of ‹_›
  rw [if_pos (o1.1 z)]
  exact (spec_ok _).2 ⟨w, rfl, o2 z⟩

/-- What a proof sends before the test, and with a kept trial. -/
def headOf (H : Glaze.Hash) (b : Block) (s : Input) (V : ℕ → F) (mask : List F) (c : Held) : Sent :=
  ⟨c.root, c.test, less V (mask.getD · 0) leafEntries, salt H b s.attempt, [], [], [], []⟩
def fullOf (M : Sent) (V : ℕ → F) (mask : List F) (K : List ℤ × List F × List ℤ) : Sent :=
  { M with masked := K.2.1, z := K.2.2, later := less V (mask.getD · 0) laterEntries
           flips := (List.range' 595 215).map fun p => ((V p).val + (mask.getD p 0).val) % 2 }
theorem begun_bind {β : Type} (H) (b : Block) (hold s cap x r fresh) (k : Except Fail (Held × Sent × List Law) → Option β) :
    begun H S b hold s cap x r fresh >>= k =
    if ¬ s.Formed ∨ s.context ≠ b.context ∨ cap.length ≠ 2 ^ (L - 5) * 48 then k (.error .form) else
    match witness b s x r with
    | none => k (.error .witness)
    | some V => masks H S b >>= fun v => (sealing S (byPlace W v.1) (coins H b.context b.seed) v.2 >>= fun y => hold y.1) >>= fun c =>
      trials H (opening H S s (headOf H b s V v.1 c)) v.1 x.a (stream H "glaze-lasting/trials" [b.context, eight s.attempt, b.seed, fresh]) 4096 0 >>= fun
      | none => k (.error .tries)
      | some K => Merged.combined H S s K.1 (fullOf (headOf H b s V v.1 c) V v.1 K) >>= fun g => k (.ok (c, fullOf (headOf H b s V v.1 c) V v.1 K, g)) := by
  unfold begun
  split
  · rfl
  cases witness b s x r with
  | none => rfl
  | some V =>
    simp only [sealed, bind_assoc]
    refine bind_congr fun v => bind_congr fun y => ?_
    simp only [pure_bind]
    refine bind_congr fun c => bind_congr fun o => ?_
    rcases o with _ | ⟨G, masked, z⟩
    · rfl
    · simp only [bind_assoc, pure_bind]; rfl

theorem less_congr {V V' g : ℕ → F} {P : List ℕ} (h : ∀ p ∈ P, V p = V' p) : less V g P = less V' g P := List.map_congr_left fun p m => by rw [h p m]
theorem open_leaf_spec {p} (h : Rel.Lay p S) (b : relation.Block) (c : glaze_joined.argument.Committed) {y} (hc : HeldIs c S y) (mask w : Slice Fp) {g V}
    (hm : Has mask.val (W * S.rows) g) (hw : Agrees w.val V) (salt : Std.Array U8 32#usize) :
    relation.open_leaf p b c mask w salt ⦃ m => m.later.val = [] ∧ m.flips.val = [] ∧
      Rel.HeadIs m S (blockOf b).context ⟨y.root, y.test, less V g leafEntries, bytes salt.val, [], [], [], []⟩ ⦄ := by
  obtain ⟨g', k1, k2, -⟩ := hw
  have P := places; have sz := h.known.size
  have hr : Short c.batch.root y.root := ⟨hc.root.1, hc.root.2.trans h.hash.2⟩
  unfold relation.open_leaf relation.open_leaf_loop glaze_joined.argument.Committed.root glaze_joined.argument.Committed.test
  simp only [lift, bind_tc_ok, ct.open, ct.open_slice, bits_eq]
  refine spec_bind (less_loop leafEntries relation.leaf_entry relation.LEAF ⟨by rw [leaf_len]; omega, by omega⟩ (fun i hi => Rel.leaf_entry_spec i (by omega)) mask w hm
    (by omega) k1 id (fun _ v => v) (fun _ _ => rfl) (fun _ _ _ => rfl) id (fun x => relation.open_leaf_loop.body mask w x.1 x.2) (fun _ _ => rfl)
    (alloc.vec.Vec.with_capacity Fp relation.LEAF) ⟨with_capacity_val _, rfl⟩) ?_
  rintro _ ⟨v, rfl, hv⟩
  step with to_vec_any _ clone_fp as ⟨t, et⟩
  have ht : Holds t.val y.test := by rw [et, deref_val]; exact hc.test.1
  refine spec_bind (h.digest b.context.to_slice (by simp) c.batch.root y.root hr _ y.test (by rw [deref_val]; exact ht)) fun d hd => ?_
  exact (spec_ok _).2 ⟨rfl, rfl, hr, ht, by simpa [blockOf] using hd, ⟨less_congr k2 ▸ hv, by simp [less, leaf_len]⟩, rfl⟩
theorem after_test_spec {ctx} {s : Input} (mask w : Slice Fp) {U V N} (hm : Has mask.val N (U.getD · 0)) (hN : 2096 ≤ N) (hw : Agrees w.val V) (m) {M}
    (h0 : m.later.val = [] ∧ m.flips.val = []) (hh : Rel.HeadIs m S ctx M) (t) (ht : After t.x label (opening cshake S s M)) (k) {K} (hk : KeptIs k K) :
    relation.after_test mask w { m with masked := k.masked, z := k.z } t ⦃ t' m' =>
      Rel.SentIs m' S ctx (fullOf M V U K) ∧ After t'.x label (closing cshake S s (fullOf M V U K)) ⦄ := by
  obtain ⟨g', k1, -, k3, k4⟩ := hw
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hk
  have P := places
  unfold relation.after_test relation.after_test_loop0
  refine spec_bind (less_loop laterEntries relation.later_entry relation.LATER ⟨by rw [later_len]; omega, by omega⟩ (fun i hi => Rel.later_entry_spec i (by omega))
    mask w hm hN k1 relation.Sent.later (fun m v => { m with later := v }) (fun _ _ => rfl) (fun _ _ _ => rfl) id
    (fun x => relation.after_test_loop0.body mask w x.1 x.2) (fun _ _ => rfl) { m with masked := k.masked, z := k.z } ⟨h0.1, rfl⟩) ?_
  rintro _ ⟨v, rfl, hv⟩
  refine spec_bind (flips_loop mask w hm hN k1 { m with masked := k.masked, z := k.z, later := v } h0.2) ?_
  rintro _ ⟨u, rfl, hu'⟩
  have Q : Rel.SentIs { m with masked := k.masked, z := k.z, later := v, flips := u } S ctx (fullOf M V U K) :=
    ⟨⟨hh.root, hh.test, hh.block, hh.leaf, hh.salt⟩, ⟨a3, a4⟩, ⟨a5, a6, fun x hx => (a7 x hx).trans (by decide)⟩,
      ⟨by rw [less_congr k3] at hv; exact hv, by simp [fullOf, less, later_len]⟩, by
        refine ⟨?_, by simp [fullOf], fun x hx => ?_⟩
        · rw [hu']
          show _ = (List.range' 595 215).map fun p => ((V p).val + (U.getD p 0).val) % 2
          refine List.map_congr_left fun p hp => ?_
          have := List.mem_range'_1.1 hp
          rw [← Nat.add_sub_cancel' this.1, k4 _ (by omega)]
        · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; omega⟩
  step with Rel.with_mask_spec t ht (alloc.vec.Vec.deref k.masked) _ (by rw [deref_val]; exact a3) as ⟨t1, _, h1, _⟩
  step with Rel.absorb_later_spec t1 h1 Q as ⟨t2, h2⟩
  exact ⟨Q, h2⟩
theorem draws_spec (s : relation.Statement) (b : relation.Block) (fresh : Slice U8) (h : fresh.length < 2 ^ 32) : relation.draws s b fresh ⦃ d =>
    Gives d (stream cshake "glaze-lasting/trials" [(blockOf b).context, eight s.attempt.val, (blockOf b).seed, bytes fresh.val]) 0 ⦄ := by
  unfold relation.draws
  simp only [lift, bind_tc_ok]
  refine spec_mono (Glaze.draw_new_spec (l := "glaze-lasting/trials") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ ?_) fun d g => ?_
  · simp only [Slice.length] at h; simp; omega
  · simpa [parts, blockOf, u64_to_le, eight] using g

end Refine.GlazeLasting.Prover
