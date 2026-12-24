import Refine.GlazeLasting.Proof.Relation.Lay
/-! # Offsets, pairs and lengths -/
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
/-- A loop that writes the values x at the places of the entries e. -/
theorem place_loop {β : Type} {rows} (k : Known W rows) (out : zeroize.Zeroizing Fps → β)
    (body : Span × zeroize.Zeroizing Fps → Result (ControlFlow (Span × zeroize.Zeroizing Fps) β))
    (a : List (ℕ × F)) (e : List ℕ) (x : List F) (n : Usize) (hn : e.length = n.val ∧ x.length = n.val ∧ ∀ i < n.val, e[i]! < 2096) (v)
    (h : Has v.val.val (W * rows) (placed a ∘ entryAt W))
    (hs : ∀ (i : Usize) it it' w g, i.val < n.val → nextOf it = ok (some i, it') → Has w.val.val (W * rows) g →
      body (it, w) ⦃ r => ∃ w', r = cont (it', w') ∧ Has w'.val.val (W * rows) (Function.update g (place W e[i.val]!) (x.getD i.val 0)) ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = done (out w) ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => ∃ w, r = out w ∧ Has w.val.val (W * rows) (placed (a ++ e.zip x) ∘ entryAt W) ⦄ := by
  have lz : (e.zip x).length = n.val := by simp [hn]
  have pf := place_facts k; have sz := k.size
  refine index_loop body (fun j w => Has w.val.val (W * rows) (placed (a ++ (e.zip x).take j) ∘ entryAt W)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' w hi eq q
    refine spec_mono (hs i it it' w _ hi eq q) ?_
    rintro _ ⟨w', rfl, q'⟩
    refine ⟨w', rfl, q'.congr fun j hj => ?_⟩
    have b := hn.2.2 _ hi
    rw [List.take_succ_eq_append_getElem (by omega), ← List.append_assoc, List.getElem_zip, ← getElem!_pos e _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [placed, List.foldl_append, List.foldl_cons, List.foldl_nil, Function.comp_apply]
    by_cases c : j = place W e[i.val]!
    · rw [c, Function.update_self, (pf _ (by omega)).2.1, Function.update_self]
    · have : entryAt W j ≠ e[i.val]! := fun z => c (by rw [← z, (pf _ hj).2.2.2])
      rw [Function.update_of_ne c, Function.update_of_ne this, Function.comp_apply]
  · intro it it' w eq q
    exact spec_mono (hd it it' w eq) fun r hr => ⟨_, hr, w, rfl, by rwa [← lz, List.take_length] at q⟩
theorem offsets_spec {p} {S : Sizes W L} (h : Lay p S) {m ctx M} (hm : SentIs m S ctx M) :
    relation.offsets p m ⦃ d => Holds d.val.val ((List.range (W * S.rows)).map (offsets W M)) ⦄ := by
  unfold relation.offsets relation.offsets_loop0 relation.offsets_loop1 relation.offsets_loop2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, py, -, -, pl, pt, -⟩ := places_val
  have pf := place_facts h.known; have sz := h.known.size
  have a1 := Has.of_holds' hm.leaf.1 hm.leaf.2; have a2 := Has.of_holds' hm.masked.1 hm.masked.2; have a3 := Has.of_holds' hm.later.1 hm.later.2
  have lm := a2.length
  step with size_spec h as ⟨n, hn⟩
  step with zeros_spec n as ⟨v, hv⟩
  step as ⟨d, hd⟩
  rw [hn, ← hd] at hv
  refine spec_bind (place_loop h.known (fun d => (m, d)) _ [] leafEntries M.leaf _ ⟨by rw [pl]; decide +kernel, by rw [pl, hm.leaf.2], by rw [pl]; decide +kernel⟩ d hv ?_ ?_) ?_
  · intro i it it' w g hi e q
    simp only [relation.offsets_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with vec_get m.leaf i a1 (by omega) as ⟨f, c, v⟩
    step with leaf_entry_spec i (by omega) as ⟨k, hk, bk⟩
    step with place_spec h k (by omega) as ⟨j, hj⟩
    step with vec_at w.val j q (hj ▸ (pf _ (by omega)).1) as ⟨_, back, o⟩
    exact ⟨_, rfl, by rw [← hk, ← hj, ← v]; exact o.put f c⟩
  · intro it it' w e
    simp [relation.offsets_loop0.body, e]
  rintro _ ⟨d1, rfl, q1⟩
  have r (i : ℕ) (hi : i < 70) : (List.range' 268 M.masked.length)[i]! = 268 + i := by
    rw [getElem!_pos (List.range' _ _) _ (by rw [List.length_range', hm.masked.2]; exact hi), List.getElem_range', one_mul]
  refine spec_bind (place_loop h.known id _ _ (List.range' 268 M.masked.length) M.masked _ ⟨by simp [lm, hm.masked.2], by simp [lm, hm.masked.2],
    fun i hi => by rw [r i (by simpa [lm] using hi)]; simp [lm] at hi; omega⟩ d1 q1 ?_ ?_) ?_
  · intro i it it' w g hi e q
    have hi : i.val < 70 := by simpa [lm] using hi
    simp only [relation.offsets_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with vec_get m.masked i a2 hi as ⟨f, c, v⟩
    step as ⟨k, hk⟩
    step with place_spec h k (by omega) as ⟨j, hj⟩
    step with vec_at w.val j q (hj ▸ (pf _ (by omega)).1) as ⟨_, back, o⟩
    exact ⟨_, rfl, by rw [r _ hi, ← py, ← hk, ← hj, ← v]; exact o.put f c⟩
  · intro it it' w e
    simp [relation.offsets_loop1.body, e]
  rintro d' ⟨d2, e2, q2⟩
  obtain rfl : d2 = d' := e2.symm
  refine spec_mono (place_loop h.known id _ _ laterEntries M.later _ ⟨by rw [pt]; decide +kernel, by rw [pt, hm.later.2], by rw [pt]; decide +kernel⟩ d2 q2 ?_ ?_) ?_
  · intro i it it' w g hi e q
    simp only [relation.offsets_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with vec_get m.later i a3 (by omega) as ⟨f, c, v⟩
    step with later_entry_spec i (by omega) as ⟨k, hk, bk⟩
    step with place_spec h k (by omega) as ⟨j, hj⟩
    step with vec_at w.val j q (hj ▸ (pf _ (by omega)).1) as ⟨_, back, o⟩
    exact ⟨_, rfl, by rw [← hk, ← hj, ← v]; exact o.put f c⟩
  · intro it it' w e
    simp [relation.offsets_loop2.body, e]
  · rintro d' ⟨d3, e3, q3⟩
    obtain rfl : d3 = d' := e3.symm
    exact q3
/-- The pairs that setup lists. -/
theorem setup_pairs {p} {S : Sizes W L} (h : Lay p S) {post} (k : ∀ v, pairsOf v.val = pairs S.rows → glaze_joined.argument.Setup.new p v ⦃ post ⦄) :
    relation.setup p ⦃ post ⦄ := by
  unfold relation.setup relation.setup_loop0 relation.setup_loop1 relation.setup_loop2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pp, ps⟩ := places_val
  have big := usize_big
  have r' := h.rows
  have r : 81 ≤ S.rows ∧ S.rows ≤ 84 := by have := h.known; unfold Known at this; omega
  refine spec_bind (pairs_loop _ (fun i => [(i, i)]) _ _ _ (by simp) (by simp) (by simp [pp]) ?_ ?_) fun v hv => ?_
  · intro i it it' w hi e hw
    simp only [relation.setup_loop0.body, e, bind_tc_ok]
    step as ⟨w', hw'⟩
    exact ⟨w', rfl, by simp [pairsOf, hw']⟩
  · intro it it' w e; simp only [relation.setup_loop0.body, e, bind_tc_ok]; rfl
  have l1 : v.val.length = 6 := by simpa [pairsOf, pp] using congrArg List.length hv
  refine spec_bind (pairs_loop _ (fun i => [(i, i + 6)]) _ _ _ (by simp) (by simp) (by simp [l1, pp]) ?_ ?_) fun v1 hv1 => ?_
  · intro i it it' w hi e hw
    simp only [relation.setup_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨w', hw'⟩
    exact ⟨w', rfl, by simp [pairsOf, hw', hj, pp]⟩
  · intro it it' w e; simp only [relation.setup_loop1.body, e, bind_tc_ok]; rfl
  have l2 : v1.val.length = 12 := by simpa [pairsOf, l1, pp] using congrArg List.length hv1
  refine spec_bind (pairs_loop _ (fun i => [(i, i)]) _ _ _ (by omega) (by simp) (by simp [l2]; omega) ?_ ?_) fun v2 hv2 => k v2 ?_
  · intro i it it' w hi e hw
    simp only [relation.setup_loop2.body, e, bind_tc_ok]
    step as ⟨w', hw'⟩
    exact ⟨w', rfl, by simp [pairsOf, hw']⟩
  · intro it it' w e; simp only [relation.setup_loop2.body, e, bind_tc_ok]; rfl
  rw [hv2, hv1, hv, r', pp, ps, show pairsOf (alloc.vec.Vec.with_capacity (Usize × Usize) p.rows).val = [] from rfl]
  have := h.known
  generalize S.rows = n at this
  rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
theorem sent_bits : relation.SENT ⦃ r => r.val = 22839 ⦄ := by
  unfold relation.SENT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pl, pt, -⟩ := places_val
  obtain ⟨t1, t2⟩ := test_rows
  have := usize_big
  rw [constants.2.2.2.2.2.2.2.1]
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  have e : i4.val = 26 := by scalar_tac
  step as ⟨i5, h5⟩; rw [e, t1] at h5
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  omega

end Refine.GlazeLasting.Rel
