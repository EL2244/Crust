import Refine.GlazeJoined.Proof.Prove.Key
/-! # The proof on a key block, and the lengths of what the provers give -/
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

attribute [local irreducible] leafPlaces laterPlaces combinations finish laws keyLaws masks trials witness sealing testChallenge
open Fips204 (integerToBits bytesToBits bitsToBytes)
theorem short_len (H n l x) : (short H n l x).length = n := Glaze.Argument.read_length ..
theorem grown_len (H S leaf h i) : (grown H S leaf (h + 1) i).length = S.hash := short_len ..
theorem onCap_good {H S ctx x cap y} (h : onCap H S ctx x cap = some y) : y.cap = cap ∧ y.root.length = S.hash ∧ y.test.length = S.tests * S.span := by
  obtain ⟨γ, -, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨rfl, grown_len .., ?_⟩
  simp [Sealed.test, List.length_flatMap]
theorem reopen_good {H S ctx w f i cap y} (h : reopen H S ctx w f i cap = some y) : y.root.length = S.hash ∧ y.test.length = S.tests * S.span := by
  obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 h
  exact (onCap_good e).2
theorem commit_good {H S ctx w f i y} (h : commit H S ctx w f i = some y) : reopen H S ctx w f i y.cap = some y ∧ y.cap.length = 512 * S.hash := by
  obtain ⟨x, e0, e⟩ := Option.bind_eq_some_iff.1 h
  have c := (onCap_good e).1
  refine ⟨by rw [reopen, e0, c]; exact e, ?_⟩
  rw [c, List.length_flatMap, List.map_congr_left (g := fun _ => S.hash) fun a _ => grown_len H S _ 4 a, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]
theorem toBytes_len (b : List Bool) : (bitsToBytes b).length = (b.length + 7) / 8 := by simp [bitsToBytes]
theorem key_len {H L ctx y off γ l T u} (hL : L = narrow ∨ L = wide) (hy : y.root.length = L.key.hash ∧ y.test.length = L.key.tests * L.key.span)
    (h : finish H L.key ctx keyPairs y off γ l T = some (some u)) : (bitsToBytes (bytesToBits y.root ++ bitsF y.test ++ u)).length ≤ L.keyProof := by
  have := finish_length (by rcases hL with rfl | rfl <;> simp [Fine]) h
  rw [toBytes_len, List.length_append, List.length_append, octets_len, bitsF_len, hy.1, hy.2, Layout.keyProof]
  omega

theorem key_commit (w64 : Words64) {b L} (h : BlockOk b L) : Runs (keyblock.commit b) (commitKey cshake L (blockOf b)) Padded := by
  unfold keyblock.commit commitKey
  rw [keyHeld_eq, Option.bind_eq_bind, Option.map_bind]
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨s, g⟩
  refine Runs.bind (values_runs h s (show Gives s (coins cshake (blockOf b).context (blockOf b).seed) 0 by simpa [blockOf] using g)) ?_
  rintro ⟨⟨v, _⟩, s1⟩ ⟨V, j⟩ - ⟨m1, m2, -, g1⟩
  simp only [uncurry_apply_pair]
  refine Runs.step ?_
  step with key_setup h.1 as ⟨su, hu, _⟩
  have run := commit_runs w64 hu b.context.to_slice (by simp) (alloc.vec.Vec.deref v.val) _ ⟨by rw [deref_val]; exact m1, by
    rw [← m1.length, m2, (test_facts h.1).2.2.2.2.2.2.2.1]⟩ s1 g1
  rw [to_slice_val] at run
  refine Runs.map run ?_
  rintro ⟨⟨p, _⟩, _⟩ y - ⟨r1, -⟩
  exact (spec_ok _).2 r1

theorem key_prove (w64 : Words64) {b L} (h : BlockOk b L) (U : Upsilon) (hU : RowWords U) (binding : Digest) :
    Runs (keyblock.prove b binding U) (proveKey cshake L (blockOf b) (bytes binding.val) (rowsOf U)) fun r y => made r = y := by
  have sf := sizes_facts h.1
  have r76 := (test_facts h.1).2.2.2.2.2.2.2.1
  have cs : argument.coins b.context.to_slice b.seed ⦃ s => Gives s (coins cshake (blockOf b).context (blockOf b).seed) 0 ⦄ :=
    spec_mono (coins_spec b.context.to_slice (by simp) b.seed) fun s g => by simpa [blockOf] using g
  unfold keyblock.prove proveKey
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, ct.open]
  refine Runs.step ?_
  step with cs as ⟨s, g⟩
  refine Runs.bind (values_runs h s g) ?_
  rintro ⟨⟨v, left⟩, s1⟩ ⟨V, j⟩ eV ⟨m1, m2, m3, g1⟩
  simp only [uncurry_apply_pair]
  dsimp only at m1 m2 m3 g1
  split
  · rw [if_pos (by by_contra c; have := m3.2 fun p m => by_contra fun d => c ⟨p, m, d⟩; scalar_tac)]; exact Runs.ok rfl
  rw [if_neg (fun ⟨p, m, d⟩ => d (m3.1 (zero_of ‹_›) p m)), keyHeld_eq, show Glaze.Argument.many _ _ 0 = some (V, j) from eV,
    show ∀ g : List F × ℕ → Option Held, (some (V, j) >>= g) = g (V, j) from fun _ => rfl]
  refine Runs.step ?_
  step with tie_spec b.kappa b.nu h.2 U hU as ⟨t, t1, t2⟩
  unfold keyblock.argue argument.Committed.root argument.Committed.test
  simp only [lift, bind_tc_ok, bind_assoc_eq, ct.open_slice]
  refine Runs.step ?_
  step with key_setup h.1 as ⟨su, hu, ep⟩
  have hv : Holds (alloc.vec.Vec.deref v.val).val (keyFront (blockOf b) 128 ++ V) ∧ (keyFront (blockOf b) 128 ++ V).length = 17 * L.key.rows :=
    ⟨by rw [deref_val]; exact m1, by rw [← m1.length, m2, r76]⟩
  have run := commit_runs w64 hu b.context.to_slice (by simp) _ _ hv s1 g1
  rw [to_slice_val] at run
  refine Runs.bind run ?_
  rintro ⟨⟨_, cap⟩, c1⟩ y ey ⟨-, r2, r3⟩
  simp only [uncurry_apply_pair, bind_assoc_eq]
  refine Runs.step ?_
  step with cs as ⟨s2, g2⟩
  have again := values_runs h s2 g2
  rw [show Glaze.Argument.many _ _ 0 = some (V, j) from eV] at again
  unfold Runs at again
  refine Runs.step (spec_mono again ?_)
  rintro ⟨_, s3⟩ ⟨-, -, -, g3⟩
  simp only [uncurry_apply_pair, bind_assoc_eq]
  have re := reopen_runs w64 hu b.context.to_slice (by simp) _ _ hv s3 g3 (alloc.vec.Vec.deref cap) (by
    rw [← r3, ← r2]; simp [text])
  rw [to_slice_val, deref_val, show bytes cap.val = y.cap from r2, show reopen cshake L.key (bytes b.context.val) _ _ (V, j).2 _ = some y from (commit_good ey).1] at re
  unfold Runs at re
  refine Runs.step (spec_mono re ?_)
  rintro ⟨_, _⟩ ⟨c, rfl, hc⟩
  simp only [uncurry_apply_pair, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc_eq]
  have ht : Holds (alloc.vec.Vec.deref c.batch.test).val y.test := by rw [deref_val]; exact hc.test.1
  refine Runs.step ?_
  step with block_digest_spec hu.fine hu.p b.context.to_slice (by simp) c.batch.root y.root hc.root _ y.test ht as ⟨d, hd⟩
  refine Runs.step ?_
  step with key_opening_spec hu b.context.to_slice (by simp) d _ ⟨hd, short_len ..⟩ binding U hU t t1 as ⟨T, hT⟩
  rw [to_slice_val, t2] at hT
  refine Runs.step ?_
  step with key_proof_spec h.1 as ⟨n, _⟩
  refine Runs.step ?_
  step with writer_new n as ⟨w0, h0⟩
  refine Runs.step ?_
  step with padded_head hc.root.1 (hc.root.2.trans hu.p.hash.symm) (hu.p.hash ▸ sf.2.1) as ⟨x, ex, lx⟩
  refine Runs.step ?_
  step with writer_bytes w0 h0 x (by rw [lx, hu.p.hash]; simp; omega) as ⟨w1, h1⟩
  rw [ex, List.nil_append] at h1
  refine Runs.step ?_
  step with writer_fps w1 h1 _ y.test ht (by rw [octets_len, hc.root.2, hc.test.2]; omega) as ⟨w2, h2⟩
  refine Runs.step ?_
  step with alloc.vec.from_elem_spec _ _ _ (clone_fp _) as ⟨o, eo, _⟩
  have ho : Holds (alloc.vec.Vec.deref o).val ((List.range (17 * L.key.rows)).map (0 : ℕ → F)) := by
    rw [deref_val, eo, show (0 : ℕ → F) = fun _ => 0 from rfl, List.map_const', List.length_range, ← hv.2, ← hv.1.length, Slice.len_val]
    exact Holds.replicate _ Glaze.zero_canon Glaze.zero_fp
  refine Runs.bind (t2 ▸ key_sums_runs w64 hu r76 U hU t t1 T hT) ?_
  intro sums γ _ hγ
  have lb : (bytesToBits y.root ++ bitsF y.test).length < 2 ^ 20 := by rw [List.length_append, octets_len, bitsF_len, hc.root.2, hc.test.2]; omega
  have fin := finish_runs w64 hu b.context.to_slice (by simp) c y hc _ _ ho (alloc.vec.Vec.deref sums) γ (by rw [deref_val]; exact hγ) T hT w2 _
    ⟨h2, by omega⟩
  rw [to_slice_val] at fin
  refine Runs.bind (fin.also fun r e => show ∀ u, r = some u → u.length ≤ 2 ^ 20 ∧
      (bitsToBytes (bytesToBits y.root ++ bitsF y.test ++ u)).length ≤ L.keyProof from fun u eu =>
    ⟨by have := finish_length hu.fine (eu ▸ e); omega, key_len h.1.known ⟨hc.root.2, hc.test.2⟩ (eu ▸ e)⟩) ?_
  rintro ⟨ok1, out1⟩ r - ⟨⟨r1, r4⟩, r5⟩
  simp only [uncurry_apply_pair]
  refine Runs.some ?_
  cases r with
  | none => rw [if_neg (by simpa using r1)]; simp only [bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 rfl
  | some u =>
    rw [if_pos (by simpa using r1)]
    simp only [bind_assoc_eq, bind_tc_ok, uncurry_apply_pair]
    step with writer_finish out1 (r4 u rfl) (by have := r5 u rfl; rw [List.length_append]; omega) as ⟨z, ez, _⟩
    step with key_proof_spec h.1 as ⟨k, ek⟩
    step as ⟨z', ez'⟩
    refine congrArg Except.ok ?_
    have le := (r5 u rfl).2
    rw [← ez] at le ⊢
    have le : z.val.length ≤ k.val := by simpa [text, ek] using le
    rw [text, ez', List.resize, if_pos (by omega), List.take_of_length_le le, bytes_append, ← ek]
    simp [text, zeros, bytes]
    exact .inr rfl

theorem trials_good {H L T mask a f} : ∀ n i {x}, trials H L T mask a f n i = some (some x) → x.2.1.length = L.rows ∧ x.2.2.length = L.rows := by
  intro n
  induction n with
  | zero => intro i x h; unfold trials at h; cases h
  | succ n ih =>
    intro i x h
    unfold trials at h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨G, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h; simp
    · exact ih _ h
theorem lengths : Lengths := by
  intro H L b hL
  refine ⟨fun y h => ?_, fun s cap x r fresh y h _ _ => ?_, fun binding U y h => ?_⟩
  · obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨short_len .., (commit_good e).2⟩
  · unfold prove at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o, et, h⟩ := Option.bind_eq_some_iff.1 h
    rcases o with _ | ⟨G, masked, z⟩
    · cases h
    obtain ⟨γ, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_ | u, ef, h⟩ := Option.bind_eq_some_iff.1 h
    · cases h
    cases h
    have := finish_length (by rcases hL with rfl | rfl <;> simp [Fine]) ef
    have k := trials_good _ _ et
    have g := reopen_good e
    rw [toBytes_len, List.length_append, sent_len, Layout.mostProof]
    simp only [less, salt, List.length_map, List.length_range', leaf_len, later_len, Glaze.Argument.read_length, g.1, g.2] at k ⊢
    omega
  · unfold proveKey at h
    obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
    obtain ⟨c, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨γ, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_ | u, ef, h⟩ := Option.bind_eq_some_iff.1 h
    · cases h
    cases h
    rw [keyHeld_eq] at e
    obtain ⟨q, -, e⟩ := Option.bind_eq_some_iff.1 e
    have := key_len hL (reopen_good (commit_good e).1) ef
    rw [List.length_append, zeros, List.length_replicate]
    omega

end Refine.GlazeJoined.Prover
