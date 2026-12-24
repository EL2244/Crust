import Refine.GlazeLasting.Proof.Relation.Sums
import Refine.GlazeLasting.Proof.Relation.Tossed
import Refine.GlazeLasting.Proof.Argue.Tossed.Arg.Check
/-! # The tossed verifier -/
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

theorem checks : ChecksClaim := by
  refine fun w64 => ⟨fun s root x g γ P π hs hx hγ hP hπ => ?_⟩
  dsimp only [GlazeLasting.Relation.spec]
  unfold relation.tossed.verify verifyTossed
  refine Glaze.Runs.step (spec_mono (well_formed_spec' s) fun b hb => ?_)
  by_cases hf : (input s).Formed
  swap
  · rw [if_neg (by rwa [hb]), if_pos (.inl hf)]; exact Glaze.Runs.ok .none
  rw [if_pos (hb.2 hf)]
  simp only [first_eq, bind_tc_ok]
  by_cases short : (bytes π.val).length < 8772
  · rw [if_pos (by simp at short; scalar_tac), if_pos (.inr short)]; exact Glaze.Runs.ok .none
  have long : 8772 ≤ π.val.length := by simpa using short
  rw [if_neg (by scalar_tac), if_neg (by simp only [hf, short]; simp)]
  have head : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) π ⟨8772#usize⟩ ⦃ u => bytes u.val = (bytes π.val).take 8772 ⦄ := by
    step as ⟨u, u1, u2⟩
    rw [u1]; simp [bytes, List.slice]
  refine Glaze.Runs.step (spec_mono head fun u eu => ?_)
  simp only [glaze_proof.pack.Reader.new, lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (P₀ := fun v : Slice U8 => bytes v.val = (bytes π.val).drop 8772) ?_ fun v ev => ?_)
  · step as ⟨v, v1⟩
    rw [v1]; simp [bytes]
  have l1 : ((bytes π.val).take 8772).length < 2 ^ 32 := by rw [List.length_take]; omega
  have l2 : ((bytes π.val).drop 8772).length < 2 ^ 32 := by rw [List.length_drop, bytes_length]; simp only [Slice.length] at hπ; omega
  generalize (bytes π.val).take 8772 = A at *
  generalize (bytes π.val).drop 8772 = B at *
  rw [← bind_assoc_eq]
  refine Glaze.Runs.step (spec_mono test_size fun n hn => ?_)
  refine Glaze.Runs.step (spec_mono (soft_fps w64 l2 ⟨v, 0#usize, true⟩ (s := some 0) ⟨ev, rfl, rfl, Nat.zero_le _⟩ n) ?_)
  rw [hn]
  generalize readF B 540 (some 0) = y
  obtain ⟨V, j⟩ := y
  rintro ⟨test, r2⟩ ⟨c1, c2, c3⟩
  dsimp only at c1 c2 c3 ⊢
  have lc : s.context.to_slice.length ≤ 136 := by simp
  refine Glaze.Runs.step (spec_mono (read_entries_spec w64 (tossed_lay p_is) _ lc root x hx test V c1 l1 ⟨u, 0#usize, true⟩ (s := some 0)
    ⟨eu, rfl, rfl, Nat.zero_le _⟩) ?_)
  have keep : (readEntries A x V (some 0)).1.root = x ∧ (readEntries A x V (some 0)).1.test = V := by rw [readEntries_eq]; exact ⟨rfl, rfl⟩
  generalize readEntries A x V (some 0) = y at keep ⊢
  obtain ⟨M, i⟩ := y
  rintro ⟨m, r⟩ ⟨hm, hr, hz⟩
  rw [to_slice_val] at hm
  dsimp only at hm hr hz keep ⊢
  simp only [uncurry_apply_pair, glaze_joined.short.bounded, bind_assoc_eq, bind_tc_ok]
  have ez : ints m.z.deref.val = M.z := by rw [deref_val, hm.z.1]
  refine Glaze.Runs.step (spec_mono (squares_spec m.z.deref (ez ▸ sq_small hz (by have := hm.z.2.1; omega))) fun q hq => ?_)
  have bd : relation.TEST.bound.val = narrow.bound := test_eq ▸ narrow_is.test.2.2.1
  rw [ez] at hq
  by_cases big : narrow.bound < Glaze.sq M.z
  · rw [if_neg (by scalar_tac), if_pos big]; exact Glaze.Runs.ok .none
  rw [if_pos (by scalar_tac), if_neg big]
  refine Glaze.Runs.step (spec_mono (tossed_setup p_is) fun su ⟨hu, _⟩ => ?_)
  refine Glaze.Runs.step (spec_mono (opening_spec rfl hs hf hm.toHeadIs) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (with_mask_spec t ht m.masked.deref M.masked (by rw [deref_val]; exact hm.masked.1)) ?_)
  rintro ⟨t1, s3⟩ ⟨h1, h3⟩
  refine Glaze.Runs.bind (matrix_runs s3 h3) ?_
  rintro ⟨g', _⟩ G eG hG
  simp only [uncurry_apply_pair]
  refine Glaze.Runs.step (spec_mono (absorb_later_spec t1 h1 hm) fun t2 h2 => ?_)
  have gv : ints g'.deref.val = G := by rw [deref_val]; exact hG
  subst gv
  refine Glaze.Runs.bind (sums_runs hs hf (tossed_ready hu) g'.deref (by simpa using (testMatrix_good eG).1) hm t2 h2) fun sums Γ _ hΓ => ?_
  refine Glaze.Runs.step (spec_mono (offsets_spec (tossed_lay p_is) hm) fun z ho => ?_)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Glaze.Runs.bind (Tossed.check_front_runs w64 hu l1 z.val.deref (offsets 26 M) (by rw [deref_val]; exact ho) sums.deref Γ
    (by rw [deref_val]; exact tossed_sums hΓ) t2 h2 r hr) ?_
  rintro ⟨o, t3, r1⟩ (_ | ⟨e, w, k, T1, i1⟩) - a
  · obtain rfl : o = none := a
    simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok]
    exact Glaze.Runs.ok .none
  obtain ⟨cl, rfl, g1, g2, g3, g4, g5, -, g7⟩ := a
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok]
  refine Glaze.Runs.some ?_
  step with Tossed.check_back_spec w64 hu l2 _ lc root x hx m.test.deref V ⟨by rw [deref_val, ← keep.2]; exact hm.test, c1.length.symm.trans (c2.trans (by decide +kernel))⟩
    g γ hγ.1 (by have := hγ.2; rwa [← tossed_numbers.2.2.2.2] at this) cl e w k g1 g2 g3 g4 g5 P.to_slice _ (by rw [to_slice_val]) hP r2 c3 as ⟨o, r3, e1, e2⟩
  rw [to_slice_val] at e1 e2
  change o.map _ = (checkBack cshake tossed (input s).context x V γ e w k (nats P.val) B j).map _ at e1
  change ∀ u ∈ checkBack cshake tossed (input s).context x V γ e w k (nats P.val) B j, _ at e2
  generalize checkBack cshake tossed (input s).context x V γ e w k (nats P.val) B j = y at e1 e2 ⊢
  cases y with
  | none =>
    obtain rfl : o = none := by simpa using e1
    simp only [branch_none, from_residual_eq, bind_tc_ok, Option.mem_def, reduceCtorEq, false_and, exists_false, if_false]
    exact (spec_ok _).2 .none
  | some y =>
    obtain ⟨_, rfl, -⟩ := Option.map_eq_some_iff.1 e1
    simp only [branch_some, bind_tc_ok, Option.mem_def, Option.some.injEq, exists_eq_left']
    step with soft_end w64 l1 r1 g7 as ⟨b1, _, hb1⟩
    by_cases en : Ended A i1
    swap
    · rw [if_neg (by rwa [hb1]), if_neg fun c => en c.1]; exact (spec_ok _).2 .none
    rw [if_pos (hb1.2 en)]
    step with soft_end w64 l2 r3 (e2 y rfl).1 as ⟨b2, _, hb2⟩
    by_cases en2 : Ended B y.2
    swap
    · rw [if_neg (by rwa [hb2]), if_neg fun c => en2 c.2]; exact (spec_ok _).2 .none
    rw [if_pos (hb2.2 en2), if_pos ⟨en, en2⟩]
    step with leaf_digest_spec (tossed_lay p_is) s.context.to_slice (by simp) s.attempt m.salt m.leaf.deref M.leaf (by rw [deref_val]; exact hm.leaf.1) as ⟨a, ha⟩
    rw [to_slice_val, hm.salt] at ha
    refine spec_bind head fun u' eu' => ?_
    step with string_spec s m.block _ ⟨hm.block, read_length ..⟩ u' as ⟨d, hd⟩
    exact .some ⟨⟨⟨hm.block, read_length ..⟩, ha⟩, eu' ▸ hd⟩

end Refine.GlazeLasting.Rel
