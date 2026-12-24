import Refine.GlazeLasting.Proof.Relation.Write
import Refine.GlazeLasting.Proof.Relation.Tossed
import Refine.GlazeLasting.Proof.Argue.Tossed.Commit
/-! # The tossed prover -/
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
attribute [local irreducible] Glaze.Runs leafEntries laterEntries Merged.combined masks sealing trials witness capOf rootOf
open Fips204 (integerToBits bytesToBits bitsToBytes)

theorem sealed_map {β : Type} (b : Block) (k : List F × Sealed → β) : (sealed cshake tossed b).map k = masks cshake tossed b >>= fun v =>
    (sealing tossed (byPlace 26 v.1) (coins cshake b.context b.seed) v.2).map fun y => k (v.1, y.1) := by
  unfold sealed
  cases masks cshake tossed b with
  | none => rfl
  | some v => simp only [Option.bind_eq_bind, Option.bind_some]; cases sealing tossed _ _ _ <;> rfl
/-- The steps up to the values by place, and then a step k. -/
theorem laid_runs {γ δ : Type} (b : relation.Block) (k : zeroize.Zeroizing Fps → mldsa.keccak.Stream → Result γ) (g : List F × ℕ → Option δ) (R : γ → δ → Prop) (i1)
    (hk : ∀ z c U j, Holds z.val.deref.val (byPlace 26 U) ∧ (byPlace 26 U).length = 26 * tossed.rows →
      Gives c (coins cshake (blockOf b).context (blockOf b).seed) j → Runs (k z c) (g (U, j)) R) :
    Runs (do
      let s ← lift (Array.to_slice b.context)
      let c ← glaze_joined.argument.coins s b.seed
      let (z, c1) ← relation.committed relation.tossed.P b c
      let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i1 z
      let v1 ← relation.placed relation.tossed.P (alloc.vec.Vec.deref v)
      k v1 c1) (masks cshake tossed (blockOf b) >>= g) R := by
  have h := Rel.tossed_lay Rel.p_is
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨s, g⟩
  refine Runs.bind (committed_runs h b s (by simpa [blockOf] using g)) ?_
  rintro ⟨mask, s1⟩ ⟨V, j⟩ - ⟨m1, m2, g1⟩
  simp only [uncurry_apply_pair]
  exact Runs.step (spec_mono (Rel.placed_holds h mask.val.deref ⟨by rw [deref_val]; exact m1, m2⟩) fun z ⟨z1, z2⟩ =>
    hk z s1 V j ⟨by rw [deref_val]; exact z1, z2⟩ g1)
theorem root_runs (w64 : Words64) (b : relation.Block) : Runs (relation.tossed.root b) (rootBlock cshake (blockOf b)) fun r y => Short r.1 y.1 ∧ text r.2 = y.2 := by
  rw [rootBlock, sealed_map]
  unfold relation.tossed.root
  refine laid_runs b _ _ _ _ fun z c U j hz g => ?_
  refine Runs.step (spec_mono (Rel.tossed_setup Rel.p_is) fun su ⟨hu, _⟩ => ?_)
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  have run := Tossed.root_runs w64 hu b.context.to_slice (by simp) z.val.deref _ hz c g
  rw [to_slice_val] at run
  refine Runs.map run ?_
  rintro ⟨p, _⟩ y - ⟨r1, r2, -⟩
  exact (spec_ok _).2 ⟨r1, r2⟩
theorem shaped {γ : List (List F)} (h : Shaped γ 12 93) : Glaze.Argument.Sized γ tossed.tests tossed.lines := by rw [Rel.tossed_numbers.2.2.2.2]; exact h
theorem digest_runs (b : relation.Block) (root x) (g : Slice Fps) (γ) (hr : Short root x) (hg : Coefficients g.val γ) :
    Runs (relation.tossed.digest b root g) (digestUnder cshake (blockOf b) x γ) Short := by
  rw [digestUnder, sealed_map]
  unfold relation.tossed.digest
  refine laid_runs b _ _ _ _ fun z c U j hz k => ?_
  refine Runs.step (spec_mono (Rel.tossed_setup Rel.p_is) fun su ⟨hu, _⟩ => ?_)
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  have run := Tossed.digest_under_runs hu b.context.to_slice (by simp) z.val.deref _ hz c k root x hr g γ ⟨hg.1, shaped hg.2⟩
  rw [to_slice_val] at run
  refine Runs.map run ?_
  rintro ⟨p, _⟩ y - r1
  exact (spec_ok _).2 ⟨r1, Glaze.Argument.read_length ..⟩

theorem flat_exact {α β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun x m => h x (by simp [m]), List.length_cons, add_one_mul, add_comm]
theorem front_exact {H pairs c off laws l T x} (h : Argue.front H tossed pairs c off laws l T = some (some x)) : x.1.length = 47332 := by
  unfold Argue.front at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨e, he, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have l : e.length = 5 := (Tossed.points_good he).1
  have s : tossed.sent.length = 97 := by decide +kernel
  have a := flat_exact (List.range tossed.mixes) (Argue.mixAt tossed pairs c off laws) 85 fun _ _ => by simp [Argue.mixAt, coeffs, Rel.tossed_numbers.1]
  have b := flat_exact e (fun y => tossed.sent.map (Argue.sumAt tossed c y)) 97 fun _ _ => by simp [s]
  have d := flat_exact e (Argue.maskedAt tossed c) 33 fun _ _ => by rw [Argue.maskedAt, flat_list, List.length_map, List.length_range]; rfl
  rw [List.length_range, List.flatMap_def, show tossed.mixes = 5 from rfl] at a
  simp only [List.length_append, bitsF_len, bits_len, show tossed.mixes = 5 from rfl, a, b, d, l]

attribute [local irreducible] Argue.front in
theorem fixed_runs (w64 : Words64) {s} (hs : InputOk s) (hf : (input s).Formed) (c) {y} (hc : HeldIs c tossed y)
    (mask w : Slice Fp) {U V} (hm : Has mask.val (26 * tossed.rows) (U.getD · 0)) (hw : Agrees w.val V) (m) {M} (h0 : m.later.val = [] ∧ m.flips.val = [])
    (hh : Rel.HeadIs m tossed (input s).context M) (ey : M.root = y.root ∧ M.test = y.test) (t) (ht : After t.x label (opening cshake tossed (input s) M)) (k) {K}
    (hk : KeptIs k K) : let M' := fullOf M V U K
    Runs (relation.tossed.fixed s c mask w m t k >>= fun o => core.option.Option.ok_or o relation.Fail.Tries) (Merged.combined cshake tossed (input s) K.1 M' >>= fun g =>
      (Argue.front cshake tossed (pairs 81) y (offsets 26 M') g label (closing cshake tossed (input s) M')).map fun rest =>
        rest.elim (.error .tries) fun u => let first := bitsToBytes (entryBits M' ++ u.1)
          .ok ⟨y, (input s).context, first, firstString cshake (input s) (y.digest cshake tossed (input s).context) first⟩) (Made PartIs) := by
  intro M'
  unfold relation.tossed.fixed
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, Rel.first_eq, bind_assoc_eq, ct.open]
  refine Runs.step (spec_mono (Rel.tossed_setup Rel.p_is) fun su ⟨hu, _⟩ => ?_)
  have hr := Rel.tossed_ready hu
  refine Runs.step (spec_mono (writer_new _) fun w0 p0 => ?_)
  refine step₂ ?_
  step with after_test_spec mask w hm (by decide) hw m h0 hh t ht k hk as ⟨t1, m1, Q, h1⟩
  obtain ⟨a1, a2, -, -, -, -, a7⟩ := hk
  refine Runs.step (spec_mono (write_entries_spec Q (fun v m => (a7 v m).trans_lt (by decide)) w0 p0 (by simp)) fun w3 p3 => ?_)
  rw [List.nil_append] at p3
  have l3 : (entryBits M').length = 22839 := entry_len Q
  unfold Merged.combined
  refine Runs.bind (a1 ▸ deref_val k.g ▸ Rel.sums_runs hs hf hr (alloc.vec.Vec.deref k.g) (by rw [← a2, ← a1]; simp) Q t1 h1) ?_
  intro sums γ _ hγ
  refine Runs.step (spec_mono (Rel.offsets_spec (Rel.tossed_lay Rel.p_is) Q) fun z hz => ?_)
  have run := Tossed.front_runs w64 hu c y hc (alloc.vec.Vec.deref z.val) _ (by rw [deref_val]; exact hz)
    (alloc.vec.Vec.deref sums) γ (by rw [deref_val]; exact Rel.tossed_sums hγ) t1 h1 w3 _ ⟨p3, l3 ▸ by omega⟩
  refine Runs.map (run.also fun r e => show ∀ u, r = some u → u.1.length = 47332 from fun u eu => front_exact (eu ▸ e)) ?_
  rintro ⟨b, t2, out1⟩ r - ⟨⟨r1, r2⟩, r3⟩
  simp only [uncurry_apply_pair]
  cases r with
  | none => rw [if_neg (by simpa using r1), bind_tc_ok]; exact (spec_ok _).2 rfl
  | some u =>
    have := r3 u rfl
    rw [if_pos (by simpa using r1)]
    simp only [bind_assoc_eq, bind_tc_ok]
    step with writer_finish out1 (r2 u rfl).2 (by rw [List.length_append]; exact l3 ▸ by omega) as ⟨v, ev, lv⟩
    have hb : Short m1.block (y.digest cshake tossed (input s).context) := ⟨by rw [Argue.Held.digest, ← ey.1, ← ey.2]; exact Q.block, Glaze.Argument.read_length ..⟩
    step with Rel.string_spec s m1.block _ hb v.deref as ⟨a, ha⟩
    rw [deref_val, show bytes v.val = _ from ev] at ha
    refine (spec_ok _).2 ⟨hc, rfl, ev, ?_, ha⟩
    rw [List.length_append] at lv
    replace lv : v.val.length = ((entryBits M').length + u.1.length + 7) / 8 := lv
    show (bitsToBytes (entryBits M' ++ u.1)).length = _
    rw [← ev, text, bytes_length]; omega

theorem fix_runs (w64 : Words64) (s b x) (G : Slice Fps) (γ) (hs : InputOk s) (hx : LeafOk x) (hg : Coefficients G.val γ) (cap fresh : Slice U8) (r : I64)
    (hfr : fresh.length < 2 ^ 32) : Runs (relation.tossed.fix s b cap G x r fresh)
      (fix cshake (blockOf b) (input s) (bytes cap.val) γ (leafOf x) r.val (bytes fresh.val)) (Made PartIs) := by
  have h := Rel.tossed_lay Rel.p_is
  rw [Merged.fix, begun_bind]
  unfold relation.tossed.fix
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
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨c0, g⟩
  refine Runs.bind (committed_runs h b c0 (by simpa [blockOf] using g)) ?_
  rintro ⟨mask, c1⟩ ⟨U, j⟩ - ⟨m1, m2, g1⟩
  have m1 : Holds (alloc.vec.Vec.deref mask.val).val U := by rw [deref_val]; exact m1
  have hm : Has _ (26 * tossed.rows) (U.getD · 0) := m2 ▸ Has.of m1
  have hw : Agrees (alloc.vec.Vec.deref w.val).val V := by rwa [deref_val]
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (Rel.tossed_setup Rel.p_is) fun su ⟨hu, _⟩ => ?_)
  refine Runs.step (spec_mono (Rel.placed_holds h mask.val.deref ⟨m1, m2⟩) fun z ⟨z1, z2⟩ => ?_)
  have run := Tossed.reopen_under_runs hu b.context.to_slice (by simp) z.val.deref _ ⟨by rw [deref_val]; exact z1, z2⟩ c1 g1 cap
    (by rw [bytes_length] at lc; exact lc) G γ ⟨hg.1, shaped hg.2⟩
  refine Runs.bind run ?_
  rintro ⟨_, _⟩ y - ⟨c, rfl, hc⟩
  simp only [uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  generalize under cshake tossed y.1 _ γ = y at hc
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
    exact fixed_runs w64 hs hf c hc _ _ hm hw m ⟨p1, p2⟩ hh ⟨rfl, rfl⟩ T hT _ hK

theorem open_spec (x y) (P : Std.Array Usize 11#usize) (h : PartIs x y) (hP : Rising (nats P.val)) :
    relation.tossed.Fixed.open x P ⦃ r => text r = y.opened cshake (nats P.val) ∧ r.length ≤ 21453 ⦄ := by
  obtain ⟨hc, ec, ef, lf, -⟩ := h
  have big := usize_big
  have lt : y.held.test.length = 540 := hc.test.2.trans (by rw [Rel.tossed_numbers.2.2.1]; rfl)
  have lb := Tossed.back_length (H := cshake) (ctx := y.context) (c := y.held) rfl hP
  rw [Rel.tossed_numbers.2.2.2.1] at lb
  replace lb : (back cshake tossed y.context y.held (nats P.val)).length ≤ 77688 := lb
  unfold relation.tossed.Fixed.open glaze_joined.argument.Committed.test
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, Rel.first_eq, ct.open_slice]
  step with Rel.tossed_most as ⟨n, en⟩
  step as ⟨k, ek⟩
  step with writer_new k as ⟨w0, p0⟩
  step with writer_fps w0 p0 _ y.held.test (by rw [deref_val]; exact hc.test.1) (by rw [lt]; simp) as ⟨w1, p1⟩
  rw [List.nil_append] at p1
  step with Rel.tossed_setup Rel.p_is as ⟨su, hu, _⟩
  step with Tossed.back_spec hu x.committed y.held hc x.context.to_slice (by simp) P.to_slice _ (by rw [to_slice_val]) hP w1 _
    ⟨p1, by rw [bitsF_len, lt]; omega⟩ as ⟨w2, p2⟩
  rw [to_slice_val, ec] at p2
  step with Rel.tossed_most as ⟨n', _⟩
  have l1 : x.first.val.val.length = 8772 := by rw [← lf, ← ef, text, bytes_length]
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) (alloc.vec.Vec.with_capacity U8 n') x.first.val.deref (by simp [l1]; omega) as ⟨o1, e1⟩
  step with writer_finish w2 p2 (by rw [List.length_append, bitsF_len, lt]; omega) as ⟨v, ev, lv⟩
  rw [List.length_append, bitsF_len, lt] at lv
  replace lv : v.val.length = _ := lv
  have l2 : o1.val.length = 8772 := by simp [e1, l1]
  step with extend_spec' core.clone.CloneU8 (fun _ => rfl) o1 v.deref (by simp [l2]; omega) as ⟨o2, e2⟩
  refine ⟨?_, by simp only [alloc.vec.Vec.length, e2, List.length_append, deref_val]; omega⟩
  rw [Part.opened, ← ev, ← ef, text, e2, e1]
  simp [text]

theorem fixes : FixesClaim := fun w64 =>
  ⟨root_runs w64, digest_runs, fix_runs w64, fun _ _ h => h.2.2.2.2, open_spec⟩

end Refine.GlazeLasting.Prover
