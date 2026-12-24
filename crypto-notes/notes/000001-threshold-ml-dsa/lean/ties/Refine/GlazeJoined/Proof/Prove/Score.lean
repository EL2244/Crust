import Refine.GlazeJoined.Proof.Prove.Write
import Refine.GlazeJoined.Proof.Prove.Witness
/-! # The calls of the prover of a score -/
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

attribute [local irreducible] leafPlaces laterPlaces combinations finish laws masks commit reopen trials witness
open Fips204 (integerToBits bytesToBits bitsToBytes)
theorem rows49 {l L} (h : LayoutIs l L) : 17 * L.block.rows = 833 := by rw [(test_facts h).2.2.2.2.2.2.1]

theorem leaves_runs {b L} (h : BlockOk b L) (first : U64) (x : Slice relation.Pre) (hf : first.val + x.length < 2 ^ 64) (hx : ∀ y ∈ x.val, LeafOk y) :
    Runs (relation.leaves b first x) (leaves cshake L (blockOf b) first.val (x.val.map leafOf)) fun r y => List.Forall₂ Padded r.val y := by
  have P := places
  unfold relation.leaves leaves
  simp only [lift, bind_tc_ok]
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨s, g⟩
  refine Runs.map (committed_runs h s (by simpa [blockOf] using g)) ?_
  rintro ⟨⟨mask⟩, _⟩ ⟨V, j⟩ - ⟨m1, m2, -⟩
  have hm : Has mask.val 833 (V.getD · 0) := m2 ▸ Has.of m1
  have l1 := hm.1
  simp only [uncurry_apply_pair]
  unfold relation.leaves_loop0
  let D (p : Leaf × ℕ) := leafDigest cshake L (blockOf b).context (first.val + p.2) (salt cshake (blockOf b) (first.val + p.2))
    (less (placed (leafPlaces.zip p.1.entries)) (V.getD · 0) leafPlaces)
  refine index_loop _ (fun k (r : alloc.vec.Vec Digest) => List.Forall₂ Padded r.val (((x.val.map leafOf).zipIdx.take k).map D)) _ _ _ _ (by simp)
    .nil ?_ ?_
  · intro k it it' r hk e a
    have hk : k.val < x.val.length := by simpa using hk
    have lr : r.val.length ≤ k.val := by rw [a.length_eq]; simp
    have := x.property
    simp only [relation.leaves_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, ep⟩
    step with entries_spec p (hx p (ep ▸ List.getElem_mem hk)) as ⟨z, z1, z2⟩
    have le : leafPlaces.length = (leafOf p).entries.length := by rw [leaf_len, ← z1.length, z2]
    have inner : relation.leaves_loop0_loop0 ⟨0#usize, relation.LEAF⟩ ⟨mask⟩ z ⦃ v =>
        Holds v.val.val (less (placed (leafPlaces.zip (leafOf p).entries)) (V.getD · 0) leafPlaces) ⦄ := by
      unfold relation.leaves_loop0_loop0
      refine index_loop _ (fun n (v : zeroize.Zeroizing Fps) => Has v.val.val 267 fun i =>
        (leafOf p).entries.getD i 0 - if i < n then V.getD leafPlaces[i]! 0 else 0) _ _ _ _ (by simp)
        ((show Has _ 267 _ from z2 ▸ z1.length ▸ Has.of z1).congr fun _ _ => by simp) ?_ ?_
      · rintro i it it' ⟨v⟩ hi e a
        have := a.1
        simp only [relation.leaves_loop0_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
        step as ⟨u, bk, eu, eb⟩
        step with leaf_place_spec i (by omega) as ⟨q, eq, bq⟩
        step as ⟨w, ew⟩
        have hu := eu ▸ a.get (i := i.val) (by omega); have hw := ew ▸ hm.get (i := q.val) (by omega)
        step with Glaze.sub_assign_spec u w hu.1 hw.1 as ⟨y, y1, y2⟩
        refine ⟨_, rfl, ?_⟩
        rw [eb]
        refine (Has.vset a i y1 y2).congr fun n _ => ?_
        by_cases c : n = i.val
        · rw [c, Function.update_self, hu.2, hw.2, if_neg (by omega), if_pos (by omega), sub_zero, eq]
        · rw [Function.update_of_ne c]; exact congrArg _ (if_congr (by omega) rfl rfl)
      · intro it it' v e a
        simp only [relation.leaves_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, Holds.of_get (by simp [less, leaf_len, a.1]) fun i hi => ⟨(a.2 i (a.1 ▸ hi)).1, ?_⟩⟩
        rw [a.1] at hi
        rw [(a.2 i hi).2]
        dsimp only
        rw [if_pos (by omega), less, List.getD_eq_getElem (List.map _ _) _ (by simpa [leaf_len] using hi), List.getElem_map,
          ← getElem!_pos, placed, fold_zip _ _ _ leaf_nodup le i (by rwa [leaf_len])]
    step with inner as ⟨v, hv⟩
    have c := usize_cast_u64 k
    step as ⟨n, en⟩
    step with salt_spec as ⟨t, et⟩
    step with leaf_digest_spec h.1 b.context.to_slice (by simp) n t.val _ _ (by rw [deref_val]; exact hv) as ⟨d, hd⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ' _ _ (by simpa using hk), List.map_append, er]
    refine List.rel_append a (.cons ?_ .nil)
    simp only [D, List.getElem_zipIdx, List.getElem_map, zero_add, ← ep, ← c, ← en]
    rw [et] at hd
    simpa [blockOf, ep] using hd
  · intro it it' r e a
    simp only [relation.leaves_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a⟩

theorem commits : Commits := by
  refine fun w64 L b h => ⟨?_, leaves_runs h⟩
  unfold relation.commit commitBlock
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨s, g⟩
  refine Runs.bind (committed_runs h s (by simpa [blockOf] using g)) ?_
  rintro ⟨mask, s1⟩ ⟨V, j⟩ - ⟨m1, m2, g1⟩
  simp only [uncurry_apply_pair]
  refine Runs.step ?_
  step with block_setup h.1 as ⟨su, hu, _⟩
  have run := commit_runs w64 hu b.context.to_slice (by simp) (alloc.vec.Vec.deref mask.val) V ⟨by rw [deref_val]; exact m1, m2.trans (rows49 h.1).symm⟩ s1 g1
  rw [to_slice_val] at run
  refine Runs.bind run ?_
  rintro ⟨p, _⟩ y - ⟨r1, r2, -⟩
  exact Runs.ok ⟨r1, r2⟩

theorem layout_eq_spec (l l' : form.Layout) : form.Layout.Insts.CoreCmpPartialEqLayout.eq l l' ⦃ b => b = true ↔ l = l' ⦄ := by
  have pa (p q : form.Params) : form.Params.Insts.CoreCmpPartialEqParams.eq p q ⦃ b => b = true ↔ p = q ⦄ := by
    have w (a b : Std.Array U32 2#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b ⦃ r => r = true ↔ a = b ⦄ := by
      obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice fun x y => by simp)
      have : a.to_slice = b.to_slice ↔ a = b := by
        rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
      rw [show core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok r by
        rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]]
      exact (spec_ok _).2 (h.trans this)
    cases p; cases q
    unfold form.Params.Insts.CoreCmpPartialEqParams.eq
    split_ifs
    · exact spec_mono (w _ _) fun _ e => by simp_all
    all_goals simp_all
  have te (p q : form.Test) : form.Test.Insts.CoreCmpPartialEqTest.eq p q ⦃ b => b = true ↔ p = q ⦄ := by
    cases p; cases q
    unfold form.Test.Insts.CoreCmpPartialEqTest.eq
    split_ifs <;> simp_all
  cases l; cases l'
  unfold form.Layout.Insts.CoreCmpPartialEqLayout.eq
  step with pa as ⟨a, ea⟩
  split
  · step with pa as ⟨b, eb⟩
    split
    · exact spec_mono (te _ _) fun _ e => by simp_all
    · simp_all
  · simp_all
theorem layout_inj {l L L'} (h : LayoutIs l L) (h' : LayoutIs l L') : L = L' := by
  have := h.block.hash.symm.trans h'.block.hash
  rcases h.known with rfl | rfl <;> rcases h'.known with rfl | rfl <;> first | rfl | cases this

theorem draws_spec (s : relation.Statement) (b : relation.Block) (fresh : Slice U8) (h : fresh.length < 2 ^ 32) : relation.draws s b fresh ⦃ d =>
    Gives d (stream cshake "glaze-joined/trials" [(blockOf b).context, eight s.attempt.val, (blockOf b).seed, bytes fresh.val]) 0 ⦄ := by
  unfold relation.draws
  simp only [lift, bind_tc_ok]
  refine spec_mono (Glaze.draw_new_spec (l := "glaze-joined/trials") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _ ?_) fun d g => ?_
  · simp only [Slice.length] at h; simp; omega
  · simpa [parts, blockOf, u64_to_le, eight] using g

theorem proves : Proves := by
  intro w64 L L' s b x hs hb hx cap fresh r hfr
  have first : (do
      let c ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.context b.context
      if c then do
        let e ← form.Layout.Insts.CoreCmpPartialEqLayout.eq s.numbers.layout b.layout
        ok (s.numbers, e)
      else ok (s.numbers, false)) ⦃ n (e : Bool) => n = s.numbers ∧ (e = true ↔ (input s).context = (blockOf b).context ∧ L = L') ⦄ := by
    rw [array_eq, bind_tc_ok]
    have c : s.context.val = b.context.val ↔ (input s).context = (blockOf b).context := ⟨congrArg bytes, bytes_inj.1⟩
    split
    · step with layout_eq_spec as ⟨e, he⟩
      rw [he]
      exact ⟨fun q => ⟨c.1 (congrArg _ (of_decide_eq_true ‹_›)), layout_inj hs.1 (q ▸ hb.1)⟩, fun q => LayoutIs.unique hs.1 (q.2 ▸ hb.1)⟩
    · exact (spec_ok _).2 ⟨rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun q => ‹¬ _› (decide_eq_true (Aeneas.Std.Array.ext _ _ (c.2 q.1)))⟩
  unfold relation.prove
  rw [← bind_assoc_eq]
  refine step₂ (spec_mono first ?_)
  rintro ⟨_, same⟩ ⟨rfl, es⟩
  simp only [uncurry'_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, ct.open]
  refine Runs.step ?_
  step with well_formed_spec s as ⟨ok1, e1⟩
  have form (h : ¬ ((input s).Formed ∧ same = true)) : Runs (ok (.Err relation.Fail.Form)) (if L = L' then
      prove cshake L (blockOf b) (input s) (bytes cap.val) (leafOf x) r.val (bytes fresh.val) else some (.error .form)) fun r y => made r = y := by
    split
    · rw [prove, if_pos (by tauto)]; exact Runs.ok rfl
    · exact Runs.ok rfl
  split
  swap; · exact form fun c => ‹¬ _› (e1.2 c.1)
  split
  swap; · exact form fun c => ‹¬ _› c.2
  have hf := e1.1 ‹_›
  obtain ⟨ec, rfl⟩ := es.1 ‹_›
  rw [if_pos rfl, prove]
  refine Runs.step ?_
  step with cap_bytes_spec hb.1.fine.1 hb.1.block as ⟨n, en⟩
  split
  · rw [if_pos (.inr (.inr (by rw [bytes_length]; scalar_tac)))]; exact Runs.ok rfl
  have lc : cap.length = 512 * L.block.hash := by scalar_tac
  rw [if_neg (by rw [bytes_length]; tauto), witness_eq]
  refine step₂ ?_
  step with witness_spec hs hf b hb.2 x hx r as ⟨w, off, o1, o2⟩
  split
  · rw [if_neg fun c => by have := o1.2 c; scalar_tac]; exact Runs.ok rfl
  have z : off.val = 0 := zero_of ‹_›
  obtain ⟨hw, ha⟩ := o2 z
  rw [if_pos (o1.1 z)]
  generalize valuesT _ _ _ _ _ = W at hw
  refine Runs.step ?_
  step with block_setup hb.1 as ⟨su, hu, _⟩
  refine Runs.step ?_
  step with coins_spec b.context.to_slice (by simp) b.seed as ⟨c0, g⟩
  refine Runs.bind (committed_runs hb c0 (by simpa [blockOf] using g)) ?_
  rintro ⟨mask, c1⟩ ⟨V, j⟩ - ⟨m1, m2, g1⟩
  have m1 : Holds (alloc.vec.Vec.deref mask.val).val V := by rw [deref_val]; exact m1
  have hm : Has _ 833 (V.getD · 0) := m2 ▸ Has.of m1
  have hw : Agrees L (alloc.vec.Vec.deref w.val).val W := by rwa [deref_val]
  simp only [uncurry_apply_pair]
  have run := reopen_runs w64 hu b.context.to_slice (by simp) _ V ⟨m1, m2.trans (rows49 hb.1).symm⟩ c1 g1 cap lc
  rw [to_slice_val] at run
  refine Runs.bind run ?_
  rintro ⟨_, _⟩ y - ⟨c, rfl, hc⟩
  simp only [uncurry_apply_pair, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine Runs.step ?_
  step with salt_spec as ⟨t, et⟩
  refine Runs.step ?_
  step with open_leaf_spec hb c hc _ _ hm hw t.val as ⟨m, p1, p2, hh⟩
  rw [et, ← ec] at hh
  refine Runs.step ?_
  step with opening_spec hs hf hh as ⟨T, hT⟩
  refine Runs.step ?_
  step with draws_spec s b fresh hfr as ⟨d, gd⟩
  refine Runs.bind (trials_runs w64 hb.1 T hT _ V ⟨m1, m2⟩ x.a ha d gd) ?_
  rintro ⟨o, _⟩ K - hK
  cases hK with
  | none =>
    simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact Runs.ok rfl
  | @some k K hK =>
    obtain ⟨G, masked, z⟩ := K
    simp only [uncurry_apply_pair, bind_tc_ok]
    have := conclude_runs w64 hs hf hu c hc _ _ hm hw m ⟨p1, p2⟩ hh T hT _ hK
    rw [ec] at this
    exact this

end Refine.GlazeJoined.Prover
