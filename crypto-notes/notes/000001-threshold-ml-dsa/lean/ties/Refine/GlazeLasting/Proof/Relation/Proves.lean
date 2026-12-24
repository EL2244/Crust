import Refine.GlazeLasting.Proof.Relation.Write
import Refine.GlazeLasting.Proof.Relation.Plain
import Refine.GlazeLasting.Proof.Argue.Plain.Commit
/-! # The plain prover -/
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
attribute [local irreducible] Glaze.Runs leafEntries laterEntries Merged.combined finish masks sealing onCap trials witness
open Fips204 (integerToBits bytesToBits bitsToBytes)

theorem commits (w64 : Words64) (b : relation.Block) : Runs (relation.commit b) (commitBlock cshake (blockOf b)) fun r y => Short r.1 y.1 ∧ text r.2 = y.2 := by
  have h := Rel.plain_lay Rel.plain_is
  have e : commitBlock cshake (blockOf b) = masks cshake plain (blockOf b) >>= fun v => commit cshake plain (blockOf b).context (byPlace 25 v.1)
      (coins cshake (blockOf b).context (blockOf b).seed) v.2 >>= fun c => pure (c.digest cshake plain (blockOf b).context, c.cap) := by
    simp only [commitBlock, sealed, commit, bind_assoc, pure_bind]
  rw [e]
  unfold relation.commit
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨s, g⟩
  refine Runs.bind (committed_runs h b s (by simpa [blockOf] using g)) ?_
  rintro ⟨mask, s1⟩ ⟨V, j⟩ - ⟨m1, m2, g1⟩
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (Rel.placed_holds h mask.val.deref ⟨by rw [deref_val]; exact m1, m2⟩) fun z ⟨z1, z2⟩ => ?_)
  refine Runs.step (spec_mono (Rel.plain_setup Rel.plain_is) fun su ⟨hu, _⟩ => ?_)
  have run := Plain.commit_runs w64 hu b.context.to_slice (by simp) z.val.deref _ ⟨by rw [deref_val]; exact z1, z2⟩ s1 g1
  rw [to_slice_val] at run
  refine Runs.bind run ?_
  rintro ⟨p, _⟩ y - ⟨r1, r2, -⟩
  exact Runs.ok ⟨⟨r1, Glaze.Argument.read_length ..⟩, r2⟩

theorem conclude_runs (w64 : Words64) {s su} (hs : InputOk s) (hf : (input s).Formed) (hu : Plain.SetupIs su plain (pairs 84)) (c) {y} (hc : HeldIs c plain y)
    (mask w : Slice Fp) {U V} (hm : Has mask.val (25 * plain.rows) (U.getD · 0)) (hw : Agrees w.val V) (m) {M} (h0 : m.later.val = [] ∧ m.flips.val = [])
    (hh : Rel.HeadIs m plain (input s).context M) (lt : M.test.length = 952) (t) (ht : After t.x label (opening cshake plain (input s) M)) (k) {K} (hk : KeptIs k K) :
    let M' := fullOf M V U K
    Runs (relation.conclude su s c mask w m t k) (Merged.combined cshake plain (input s) K.1 M' >>= fun g =>
      (finish cshake plain (input s).context (pairs 84) y (offsets 25 M') g label (closing cshake plain (input s) M')).map fun rest =>
        rest.elim (.error .tries) fun u => .ok (bitsToBytes (bytesToBits M'.root ++ bitsF M'.test ++ entryBits M' ++ u)))
      (Made fun v z => text v = z ∧ z.length ≤ 33147) := by
  intro M'
  have hr := Rel.plain_ready hu
  unfold relation.conclude
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine step₂ ?_
  step with after_test_spec mask w hm (by decide) hw m h0 hh t ht k hk as ⟨t1, m1, Q, h1⟩
  obtain ⟨a1, a2, -, -, -, -, a7⟩ := hk
  refine Runs.step (spec_mono Rel.plain_most fun n _ => ?_)
  refine Runs.step (spec_mono (writer_new n) fun w0 h0 => ?_)
  refine Runs.step ?_
  step with padded_head Q.root.1 (Q.root.2.trans hr.lay.hash.1.symm) (by rw [hr.lay.hash.1]; omega) as ⟨s0, es, ls⟩
  rw [hr.lay.hash.1] at ls
  refine Runs.step (spec_mono (writer_bytes w0 h0 s0 (by rw [ls]; simp)) fun w1 p1 => ?_)
  rw [es, List.nil_append] at p1
  have l1 : (bytesToBits M'.root).length = 384 := by rw [octets_len, Q.root.2]
  have l2 : (bitsF M'.test).length = 41888 := by rw [bitsF_len, show M'.test.length = 952 from lt]
  refine Runs.step (spec_mono (writer_fps w1 p1 m1.test.deref M'.test (by rw [deref_val]; exact Q.test) (by
    rw [show M'.test.length = 952 from lt]; exact l1 ▸ by omega)) fun w2 p2 => ?_)
  refine Runs.step (spec_mono (write_entries_spec Q (fun v m => (a7 v m).trans_lt (by decide)) w2 p2 (by
    rw [List.length_append]; exact l1 ▸ l2 ▸ by omega)) fun w3 p3 => ?_)
  have l3 : (bytesToBits M'.root ++ bitsF M'.test ++ entryBits M').length = 65111 := by rw [List.length_append, List.length_append, l1, l2, entry_len Q]
  unfold Merged.combined
  refine Runs.bind (a1 ▸ deref_val k.g ▸ Rel.sums_runs hs hf hr (alloc.vec.Vec.deref k.g) (by rw [← a2, ← a1]; simp) Q t1 h1) ?_
  intro sums γ _ hγ
  refine Runs.step (spec_mono (Rel.offsets_spec hr.lay Q) fun z hz => ?_)
  have run := Plain.finish_runs w64 hu s.context.to_slice (by simp) c y hc (alloc.vec.Vec.deref z.val) _ (by rw [deref_val]; exact hz)
    (alloc.vec.Vec.deref sums) γ (by rw [deref_val]; exact Rel.plain_sums hγ) t1 h1 w3 _ ⟨p3, l3 ▸ by omega⟩
  rw [to_slice_val] at run
  have sz : plain.hash = 48 ∧ plain.tests * plain.span = 952 ∧ plain.fixedBits + 8 * (plain.mostNodes * plain.hash) + 22839 ≤ 8 * 33147 := by decide +kernel
  refine Runs.map (run.also fun r e => show ∀ u, r = some u → 65111 + u.length ≤ 8 * 33147 from fun u eu => by
    have := Plain.finish_length rfl (eu ▸ e); omega) ?_
  rintro ⟨b, out1⟩ r - ⟨⟨r1, r2⟩, r3⟩
  simp only [uncurry_apply_pair]
  cases r with
  | none => rw [if_neg (by simpa using r1)]; exact (spec_ok _).2 rfl
  | some u =>
    have := r3 u rfl
    rw [if_pos (by simpa using r1)]
    step with writer_finish out1 (r2 u rfl) (by rw [List.length_append]; exact l3 ▸ by omega) as ⟨v, ev, lv⟩
    refine ⟨ev, ?_⟩
    rw [← ev, text, bytes_length]
    rw [List.length_append] at lv
    replace lv : v.val.length = ((bytesToBits M'.root ++ bitsF M'.test ++ entryBits M').length + u.length + 7) / 8 := lv
    omega

theorem proves_runs (w64 : Words64) (s b x) (hs : InputOk s) (hx : LeafOk x) (cap fresh : Slice U8) (r : I64) (hfr : fresh.length < 2 ^ 32) :
    Runs (relation.prove s b cap x r fresh) (prove cshake (blockOf b) (input s) (bytes cap.val) (leafOf x) r.val (bytes fresh.val))
      (Made fun v y => text v = y ∧ y.length ≤ 33147) := by
  have h := Rel.plain_lay Rel.plain_is
  rw [prove, begun_bind]
  unfold relation.prove
  refine Runs.step (spec_mono (tested_spec h hs b cap x hx r) fun o ho => ?_)
  split at ho
  · rw [if_pos ‹_›, ho]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact Runs.ok rfl
  rename_i form
  rw [if_neg form]
  simp only [not_or, not_not] at form
  obtain ⟨hf, ec, lc⟩ := form
  cases e : witness (blockOf b) (input s) (leafOf x) r.val with
  | none =>
    rw [e] at ho; rw [show o = _ from ho]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact Runs.ok rfl
  | some V =>
  rw [e] at ho
  obtain ⟨w, rfl, hw, ha⟩ := ho
  simp only [core.result.Result.Insts.CoreOpsTry.branch, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step (spec_mono (Rel.plain_setup Rel.plain_is) fun su ⟨hu, _⟩ => ?_)
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨c0, g⟩
  refine Runs.bind (committed_runs h b c0 (by simpa [blockOf] using g)) ?_
  rintro ⟨mask, c1⟩ ⟨U, j⟩ - ⟨m1, m2, g1⟩
  have m1 : Holds (alloc.vec.Vec.deref mask.val).val U := by rw [deref_val]; exact m1
  have hm : Has _ (25 * plain.rows) (U.getD · 0) := m2 ▸ Has.of m1
  have hw : Agrees (alloc.vec.Vec.deref w.val).val V := by rwa [deref_val]
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (Rel.placed_holds h mask.val.deref ⟨m1, m2⟩) fun z ⟨z1, z2⟩ => ?_)
  have run := Plain.reopen_runs w64 hu b.context.to_slice (by simp) z.val.deref _ ⟨by rw [deref_val]; exact z1, z2⟩ c1 g1 cap (by rw [bytes_length] at lc; exact lc)
  rw [to_slice_val] at run
  rw [← bind_assoc (m := Option)]
  refine Runs.bind run ?_
  rintro ⟨_, _⟩ y - ⟨c, rfl, hc⟩
  simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok]
  refine Runs.step ?_
  step with salt_spec as ⟨t, et⟩
  refine Runs.step ?_
  step with open_leaf_spec h b c hc _ _ hm hw t.val as ⟨m, p1, p2, hh⟩
  rw [et, ← ec] at hh
  refine Runs.step ?_
  step with Rel.opening_spec rfl hs hf hh as ⟨T, hT⟩
  refine Runs.step ?_
  step with draws_spec s b fresh hfr as ⟨d, gd⟩
  refine Runs.bind (trials_runs T hT _ U ⟨m1, m2⟩ (by decide) x.a ha w64 d gd) ?_
  rintro ⟨o, _⟩ K - hK
  cases hK with
  | none =>
    simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact Runs.ok rfl
  | @some k K hK =>
    simp only [uncurry_apply_pair, bind_tc_ok]
    have := conclude_runs w64 hs hf hu c hc _ _ hm hw m ⟨p1, p2⟩ hh hc.test.2 T hT _ hK
    rw [ec] at this
    exact this

theorem proves : ProvesClaim := fun w64 => ⟨commits w64, proves_runs w64⟩

end Refine.GlazeLasting.Prover
