import Refine.GlazeJoined.Proof.Laws
import Refine.GlazeJoined.Proof.Check
import Refine.GlazeJoined.Proof.Relation.Placed
import Refine.GlazeJoined.Proof.Relation.Transcript
/-! # The two verifiers -/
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

attribute [local irreducible] softs readF readB in
theorem readSent_eq (L : Layout) (B : Bytes) (s) : readSent L B s =
    let a := readB B L.block.hash s; let b := readF B (L.block.tests * L.block.span) a.2; let c := readF B 267 b.2; let d := readB B 32 c.2
    let e := readF B L.rows d.2; let f := softs L.rows ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26) e.2; let g := readF B 133 f.2
    let h := softs 215 (readN B 1) g.2
    (⟨a.1, b.1, c.1, d.1, e.1, f.1, g.1, h.1⟩, h.2) := rfl
theorem readF_length (B : Bytes) (n s) : (readF B n s).1.length = n := softs_length ..
theorem span_le {S} (f : Fine S) : S.tests * S.span ≤ 4096 ∧ S.hash ≤ 64 ∧ S.mostNodes ≤ 1024 := by rcases f with rfl | rfl | rfl | rfl <;> decide +kernel
attribute [local irreducible] softs readF readB in
theorem read_spec (w64 : Words64) {l L} (h : LayoutIs l L) (c : Slice U8) (hc : c.length ≤ 136) {B : Bytes} (hB : B.length < 2 ^ 32) {s}
    (r : glaze_proof.pack.Reader) (hr : At B r s) : relation.read l c r ⦃ m r' => SentIs m L (bytes c.val) (readSent L B s).1 ∧ At B r' (readSent L B s).2 ∧
      ∀ x ∈ (readSent L B s).1.z, |x| ≤ 2 ^ 25 ⦄ := by
  unfold relation.read relation.read_entries relation.read_entries_loop0 relation.read_entries_loop1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pb, pl, pt, -⟩ := places_val
  obtain ⟨b1, b2, -⟩ := span_le h.fine.1
  have hh := h.block.hash; have ht := h.block.tests; have rows := h.test.1; have zb := h.test.2.2.2.1
  have big := @usize_big
  rw [readSent_eq]
  step with soft_digest w64 hB r hr l.block.digest (by omega) as ⟨root, r1, a1, a2, a3⟩
  step with test_length_spec h.fine.1 h.block as ⟨i, hi⟩
  have : l.block.tests.val * i.val ≤ 4096 := by rwa [ht, hi]
  step as ⟨i1, h1⟩
  step with soft_fps w64 hB r1 a3 i1 as ⟨test, r2, c1, c2, c3⟩
  rw [h1, ht, hi, hh] at *
  step with block_digest_spec h.fine.1 h.block c hc root _ ⟨a1, a2⟩ test.deref _ (by rw [deref_val]; exact c1) as ⟨block, hb⟩
  step with soft_fps w64 hB r2 c3 relation.LEAF as ⟨leaf, r3, d1, d2, d3⟩
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  step with soft_bytes w64 hB r3 d3 32#usize as ⟨v, r4, e1, e2, e3⟩
  have lv : (Array.repeat 32#usize 0#u8).to_slice.length = v.deref.length := by rw [Slice.length, Slice.length, deref_val, to_slice_val, Array.repeat_val, List.length_replicate]; exact e2.symm
  step as ⟨s3, e4⟩
  step with soft_fps w64 hB r4 e3 l.test.rows as ⟨masked, r5, f1, f2, f3⟩
  step as ⟨z, hz, lz⟩
  have k1 := soft_loop (fun x => relation.read_entries_loop0.body l.test.z_bits x.1 x.2.1 x.2.2) ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26)
    (fun (z : alloc.vec.Vec I64) xs => z.val.length = l.test.rows.val ∧ ints (z.val.take xs.length) = xs ∧ ∀ x ∈ xs, |x| ≤ 2 ^ 25) z.len r5 z _ f3
    ⟨lz, rfl, nofun⟩ ?_ ?_
  rotate_left
  · rintro k it it' r y s xs hk e at' lx ⟨q1, q2, q3⟩
    have hk : k.val < y.val.length := by have : z.val.length = _ := lz; simp at hk; omega
    simp only [relation.read_entries_loop0.body, e, bind_tc_ok]
    step with soft_bits w64 hB r at' l.test.z_bits (by omega) as ⟨x, r', g1, g2, g3⟩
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
  rw [show z.len.val = l.test.rows.val by simpa using lz] at k1
  step with k1 as ⟨s4, i2, b, z1, g1, g2, g3, g4⟩
  step with soft_fps w64 hB ⟨s4, i2, b⟩ g4 relation.LATER as ⟨later, r6, j1, j2, j3⟩
  have k2 := soft_loop (fun x => relation.read_entries_loop1.body x.1 x.2.1 x.2.2) (readN B 1)
    (fun (y : alloc.vec.Vec U8) xs => nats y.val = xs ∧ ∀ x ∈ xs, x ≤ 1) relation.BITS r6 (alloc.vec.Vec.with_capacity U8 relation.BITS) _ j3 ⟨rfl, nofun⟩ ?_ ?_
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
  simp only [pb, pt, pl, rows, show (32#usize).val = 32 from rfl] at d1 e1 f1 g1 g2 g3 j1 n1 n2 n3
  rw [softs_length, ← g1, List.take_length, g1] at g2
  refine ⟨⟨⟨⟨a1, a2⟩, ⟨c1, readF_length ..⟩, hb, ⟨d1, readF_length ..⟩, ?_⟩, ⟨f1, readF_length ..⟩, ⟨g2, softs_length .., fun x m => (g3 x m).trans (by norm_num)⟩,
    ⟨j1, readF_length ..⟩, n1, softs_length .., n2⟩, n3, g3⟩
  rw [Array.from_slice_val _ _ (by rw [e4, deref_val]; exact e2), e4, deref_val]; exact e1
theorem sq_small {l : List ℤ} (h : ∀ x ∈ l, |x| ≤ 2 ^ 25) (n : l.length ≤ 82) : Glaze.sq l < 2 ^ 63 := by
  have := List.sum_le_card_nsmul (l.map (· ^ 2)) (2 ^ 50) fun y m => by
    obtain ⟨x, q, rfl⟩ := List.mem_map.1 m
    exact (sq_le_sq' (abs_le.1 (h x q)).1 (abs_le.1 (h x q)).2).trans (by norm_num)
  rw [List.length_map, nsmul_eq_mul] at this
  unfold Glaze.sq
  omega
theorem most_small {L} (h : L = narrow ∨ L = wide) : L.mostProof < 2 ^ 32 ∧ L.keyProof < 2 ^ 32 := by rcases h with rfl | rfl <;> decide +kernel

theorem verifies' : Verifies := by
  intro w64 L s hs π
  unfold relation.verify verify
  refine Glaze.Runs.step (spec_mono (well_formed_spec s) fun b hb => ?_)
  by_cases hf : (input s).Formed
  swap
  · rw [if_neg (by rwa [hb]), if_pos (.inl hf)]; exact Glaze.Runs.ok .none
  rw [if_pos (hb.2 hf)]
  refine Glaze.Runs.step (spec_mono (most_proof_spec hs.1) fun n hn => ?_)
  by_cases long : L.mostProof < (bytes π.val).length
  · rw [if_pos (by simp at long; scalar_tac), if_pos (.inr long)]; exact Glaze.Runs.ok .none
  have hB : (bytes π.val).length < 2 ^ 32 := by have := (most_small hs.1.known).1; omega
  rw [if_neg (by simp at long; scalar_tac), if_neg (by simp only [hf, long]; simp)]
  simp only [glaze_proof.pack.Reader.new, lift, bind_tc_ok]
  have lc : s.context.to_slice.length ≤ 136 := by simp
  refine Glaze.Runs.step (spec_mono (read_spec w64 hs.1 _ lc hB ⟨π, 0#usize, true⟩ (s := some 0) ⟨rfl, rfl, rfl, Nat.zero_le _⟩) ?_)
  generalize readSent L (bytes π.val) (some 0) = x
  obtain ⟨M, i⟩ := x
  rintro ⟨m, r⟩ ⟨hm, hr, hz⟩
  rw [to_slice_val] at hm
  dsimp only at hm hr hz ⊢
  simp only [uncurry_apply_pair, short.bounded, bind_assoc_eq, bind_tc_ok]
  have ez : ints m.z.deref.val = M.z := by rw [deref_val, hm.z.1]
  refine Glaze.Runs.step (spec_mono (squares_spec m.z.deref (ez ▸ sq_small hz (by have := (rows_of hs.1).1; have := hm.z.2.1; omega))) fun q hq => ?_)
  have bd := hs.1.test.2.2.1
  rw [ez] at hq
  by_cases big : L.bound < Glaze.sq M.z
  · rw [if_neg (by scalar_tac), if_pos big]; exact Glaze.Runs.ok .none
  rw [if_pos (by scalar_tac), if_neg big]
  refine Glaze.Runs.step (spec_mono (opening_spec hs hf hm.toHeadIs) fun t ht => ?_)
  refine Glaze.Runs.step (spec_mono (with_mask_spec t ht m.masked.deref M.masked (by rw [deref_val]; exact hm.masked.1)) ?_)
  rintro ⟨t1, s3⟩ ⟨h1, h3⟩
  refine Glaze.Runs.bind (matrix_runs w64 hs.1 s3 h3) ?_
  rintro ⟨g, _⟩ G eG hG
  simp only [uncurry_apply_pair, relation.accept, bind_assoc_eq, lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (block_setup hs.1) fun su ⟨hu, _⟩ => ?_)
  refine Glaze.Runs.step (spec_mono (absorb_later_spec t1 h1 hm) fun t2 h2 => ?_)
  have gv : ints g.deref.val = G := by rw [deref_val]; exact hG
  subst gv
  refine Glaze.Runs.bind (sums_runs w64 hs hf hu g.deref (by simpa using (testMatrix_good eG).1) hm t2 h2) fun sums γ _ hγ => ?_
  refine Glaze.Runs.step (spec_mono (offsets_spec hs.1 hm) fun z ho => ?_)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have ck := check_runs w64 hu _ lc m.root M.root hm.root m.test.deref z.val.deref M.test ⟨by rw [deref_val]; exact hm.test.1, hm.test.2⟩ M.offsets
    (by rw [deref_val]; exact ho) sums.deref γ (by rw [deref_val]; exact hγ) t2 h2 hB r hr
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
      refine Glaze.Runs.step (spec_mono (leaf_digest_spec hs.1 _ (by simp) s.attempt m.salt m.leaf.deref M.leaf (by rw [deref_val]; exact hm.leaf.1)) fun a ha => ?_)
      rw [to_slice_val, hm.salt] at ha
      exact Glaze.Runs.ok (.some ⟨hm.block, ha⟩)
    · rw [if_neg (by rwa [hb]), if_neg en, bind_tc_ok]
      exact Glaze.Runs.ok .none

end Refine.GlazeJoined.Rel
