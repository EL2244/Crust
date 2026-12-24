import Refine.GlazeLasting.Proof.Relation.Sums
import Refine.GlazeLasting.Proof.Relation.Plain
import Refine.GlazeLasting.Proof.Argue.Plain.Check
/-! # The plain verifier -/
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

def readPlain (B : Bytes) : Soft Sent := do readEntries B (← readB B 48) (← readF B 952)
attribute [local irreducible] readEntries readF readB check testMatrix combinations laws opening closing in
theorem verify_eq (s : Input) (B : Bytes) : verify cshake s B = if ¬ s.Formed ∨ 23547 + 200 * 48 < B.length then some none else
    let (m, i) := readPlain B (some 0)
    if narrow.bound < Glaze.sq m.z then some none else (do
    let G ← testMatrix cshake (withMask (opening cshake plain s m) m.masked)
    let γ ← combinations cshake plain ((laws s G m).map (moved 25)) label (closing cshake plain s m)
    let r ← check cshake plain s.context (pairs 84) m.root m.test (offsets 25 m) γ label (closing cshake plain s m) B i
    pure (if ∃ x ∈ r, Ended B x.2 then some (opened cshake plain s m) else none)) := by
  unfold verify readPlain Merged.combined; rfl
theorem bind_two {α β γ : Type} (x : Soft α) (y : Soft β) (f : α → β → Soft γ) (s) :
    (do f (← x) (← y)) s = f (x s).1 (y (x s).2).1 (y (x s).2).2 := rfl
attribute [local irreducible] softs readF readB readEntries in
theorem read_spec (w64 : Words64) (c : Slice U8) (hc : c.length ≤ 136) {B : Bytes} (hB : B.length < 2 ^ 32) {s}
    (r : glaze_proof.pack.Reader) (hr : At B r s) : relation.read c r ⦃ m r' => SentIs m plain (bytes c.val) (readPlain B s).1 ∧
      (readPlain B s).1.test.length = plain.tests * plain.span ∧ At B r' (readPlain B s).2 ∧ ∀ x ∈ (readPlain B s).1.z, |x| ≤ 2 ^ 25 ⦄ := by
  unfold relation.read
  have hh := plain_digest
  have big := @usize_big
  have sp : plain.tests * plain.span = 952 := by decide +kernel
  step with soft_digest w64 hB r hr relation.PLAIN.digest (by omega) as ⟨root, r1, a1, a2, a3⟩
  step with Plain.test_length_spec rfl plain_is as ⟨i, hi⟩
  have : relation.PLAIN.tests.val * i.val = 952 := by rw [plain_is.tests, hi, sp]
  step as ⟨i1, h1⟩
  step with soft_fps w64 hB r1 a3 i1 as ⟨test, r2, c1, c2, c3⟩
  rw [h1, this, hh] at *
  refine spec_mono (read_entries_spec w64 (plain_lay plain_is) c hc root _ ⟨a1, a2⟩ test _ c1 hB r2 c3) ?_
  rintro ⟨m, r'⟩ ⟨b1, b2, b3⟩
  have e : readPlain B s = readEntries B (readB B 48 s).1 (readF B 952 (readB B 48 s).2).1 (readF B 952 (readB B 48 s).2).2 := by
    rw [readPlain, bind_two (readB B 48) (readF B 952) (readEntries B)]
  rw [e]
  exact ⟨b1, by rw [sp, readEntries_eq]; exact readF_length .., b2, b3⟩
theorem verifies : VerifiesClaim := by
  refine fun w64 => ⟨fun s hs π => ?_⟩
  dsimp only [GlazeLasting.Relation.spec]
  unfold relation.verify
  rw [verify_eq]
  refine Glaze.Runs.step (spec_mono (well_formed_spec' s) fun b hb => ?_)
  by_cases hf : (input s).Formed
  swap
  · rw [if_neg (by rwa [hb]), if_pos (.inl hf)]; exact Glaze.Runs.ok .none
  rw [if_pos (hb.2 hf)]
  refine Glaze.Runs.step (spec_mono plain_most fun n hn => ?_)
  by_cases long : 23547 + 200 * 48 < (bytes π.val).length
  · rw [if_pos (by simp at long; scalar_tac), if_pos (.inr long)]; exact Glaze.Runs.ok .none
  have hB : (bytes π.val).length < 2 ^ 32 := by omega
  rw [if_neg (by simp at long; scalar_tac), if_neg (by simp only [hf, long]; simp)]
  simp only [glaze_proof.pack.Reader.new, lift, bind_tc_ok]
  have lc : s.context.to_slice.length ≤ 136 := by simp
  refine Glaze.Runs.step (spec_mono (read_spec w64 _ lc hB ⟨π, 0#usize, true⟩ (s := some 0) ⟨rfl, rfl, rfl, Nat.zero_le _⟩) ?_)
  generalize readPlain (bytes π.val) (some 0) = x
  obtain ⟨M, i⟩ := x
  rintro ⟨m, r⟩ ⟨hm, lt, hr, hz⟩
  rw [to_slice_val] at hm
  dsimp only at hm lt hr hz ⊢
  simp only [uncurry_apply_pair, glaze_joined.short.bounded, bind_assoc_eq, bind_tc_ok]
  have ez : ints m.z.deref.val = M.z := by rw [deref_val, hm.z.1]
  refine Glaze.Runs.step (spec_mono (squares_spec m.z.deref (ez ▸ sq_small hz (by have := hm.z.2.1; omega))) fun q hq => ?_)
  have bd : relation.TEST.bound.val = narrow.bound := test_eq ▸ narrow_is.test.2.2.1
  rw [ez] at hq
  by_cases big : narrow.bound < Glaze.sq M.z
  · rw [if_neg (by scalar_tac), if_pos big]; exact Glaze.Runs.ok .none
  rw [if_pos (by scalar_tac), if_neg big]
  refine Glaze.Runs.step (spec_mono (opening_spec rfl hs hf hm.toHeadIs) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (with_mask_spec t ht m.masked.deref M.masked (by rw [deref_val]; exact hm.masked.1)) ?_)
  rintro ⟨t1, s3⟩ ⟨h1, h3⟩
  simp only [uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (plain_setup plain_is) fun su ⟨hu, _⟩ => ?_)
  refine Glaze.Runs.bind (matrix_runs s3 h3) ?_
  rintro ⟨g, _⟩ G eG hG
  simp only [uncurry_apply_pair, relation.accept, bind_assoc_eq, lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (absorb_later_spec t1 h1 hm) fun t2 h2 => ?_)
  have gv : ints g.deref.val = G := by rw [deref_val]; exact hG
  subst gv
  refine Glaze.Runs.bind (sums_runs hs hf (plain_ready hu) g.deref (by simpa using (testMatrix_good eG).1) hm t2 h2) fun sums γ _ hγ => ?_
  refine Glaze.Runs.step (spec_mono (offsets_spec (plain_lay hu.p) hm) fun z ho => ?_)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have ck := Plain.check_runs w64 hu _ lc m.root M.root hm.root m.test.deref z.val.deref M.test ⟨by rw [deref_val]; exact hm.test, lt⟩ (offsets 25 M)
    (by rw [deref_val]; exact ho) sums.deref γ (by rw [deref_val]; exact plain_sums hγ) t2 h2 hB r hr
  rw [to_slice_val] at ck
  refine Glaze.Runs.bind ck ?_
  rintro ⟨o, r1⟩ y - ⟨e1, e2⟩
  cases y with
  | none =>
    obtain rfl : o = none := by simpa using e1
    simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok, Option.mem_def, reduceCtorEq, false_and, exists_false, if_false]
    exact Glaze.Runs.ok .none
  | some y =>
    obtain ⟨k, rfl, -⟩ := Option.map_eq_some_iff.1 e1
    simp only [uncurry_apply_pair, branch_some, bind_tc_ok, bind_assoc_eq, Option.mem_def, Option.some.injEq, exists_eq_left']
    refine Glaze.Runs.step (spec_mono (soft_end w64 hB r1 (e2 y rfl).1) ?_)
    rintro ⟨b, r2⟩ hb
    replace hb : b = true ↔ Ended (bytes π.val) y.2 := hb
    simp only [uncurry_apply_pair]
    by_cases en : Ended (bytes π.val) y.2
    · rw [if_pos (hb.2 en), if_pos en]
      simp only [bind_assoc_eq, bind_tc_ok]
      refine Glaze.Runs.step (spec_mono (leaf_digest_spec (plain_lay hu.p) _ (by simp) s.attempt m.salt m.leaf.deref M.leaf (by rw [deref_val]; exact hm.leaf.1)) fun a ha => ?_)
      rw [to_slice_val, hm.salt] at ha
      exact Glaze.Runs.ok (.some ⟨⟨hm.block, read_length ..⟩, ha⟩)
    · rw [if_neg (by rwa [hb]), if_neg en, bind_tc_ok]
      exact Glaze.Runs.ok .none

end Refine.GlazeLasting.Rel
