import Refine.GlazeLasting.Proof.Late.Called
/-! # Prove and Fix -/
noncomputable section
namespace Refine.GlazeLasting.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Fips204 (R)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two setOf)
open GlazeJoined (Words Fours Digest cut zeros packF unpackF setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none frames frames_succ frames_none piece branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false
open Sign
open glaze_lasting.error (Abort)
open GlazeJoined (Key keyOf)
open _root_.Refine.GlazeLasting.Relation (input InputOk Short)
open Strings (front)
open MoulinUnaided.Wire (Holding)

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] {O : Relation.Fns} [Lanes.Laws] [Program.Laws] [Pool.Requests] [Streams.Laws] [Session.Base]
theorem differences_runs (w64 : Words64) {Γ κ p} {P : Pool O.Part} (h : PoolIs O Γ κ p P) (ts : P.run.toss ≠ none) {b c C} (hc : CalledIs Γ P.run.ask.L b c C) :
    Runs (sign.steps.Pool.differences p c) (P.differences C).run (Alike fun v y => text v = y ∧ y.length < 2 ^ 20) := by
  have w := w64.max
  obtain ⟨σ, m, e1, -⟩ := (seeded h.run.2 ts).session
  have rs := h.run.1.session
  have f := fits h
  rw [m] at rs
  obtain ⟨s, es, hs⟩ : ∃ s, p.run.session = some s ∧ SessionIs s σ := by revert rs; cases p.run.session <;> simp
  have ls : P.run.ask.L.used ≤ σ.slots.length := by rw [hs.fine.lasting.2.2.1, e1]; exact f.opened_length.2.2.1
  unfold sign.steps.Pool.differences Pool.differences
  rw [m, else_some, lift_ok]
  simp only [core.option.Option.as_ref, es, core.option.Option.ok_or, bind_tc_ok, branch_ok, lift]
  refine rb (Session.Base.slots hs) fun sl e2 => rb (Lanes.Laws.shares f hc.lanes.1 e2 ls) fun sh e3 => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut,
    bind_tc_ok, uncurry_apply_pair, ct.open_slice]
  have pad := Streams.Laws.add_zero_p (Array.make 1#usize [c.first.to_slice]).to_slice sh.slice hs.pairs spells_difference ⟨by simp, by simp⟩ e3
  rw [show parts _ = [C.first] by simp [parts, hc.strings.2.2]] at pad
  rw [map_option]
  have := f.squares_le
  refine Glaze.Runs.map pad fun r y _ ⟨e4, l4⟩ => spec_bind (MoulinUnaided.Wire.write_values_p (v := y) (by rw [deref_val]; exact e4) (by rw [l4, Lanes.shares_length]; omega)) fun v ev =>
    (spec_ok _).2 ⟨ev, ?_⟩
  simp only [MoulinUnaided.Wire.packMod, MoulinUnaided.Wire.pack, List.length_ofFn, List.length_map, l4, Lanes.shares_length,
    show MoulinUnaided.Wire.bitsOf Moulin.P = 44 from MoulinUnaided.Wire.clog_p]
  omega

variable (w64 : Words64) {g : glaze_joined.keys.Group} {A Φ} {K : glaze_joined.keys.Key} {p : sign.Pool} {P : Pool O.Part} (E : Premises g A Φ K)
  (h : PoolIs O (setting g A Φ) (keyOf g A K) p P)
include w64 E h
theorem witness_spec (b k : Usize) (hb : b.val < P.run.ask.L.blocks) (ts : P.run.toss ≠ none) (hk : k.val < (setting g A Φ).per) (st : relation.Statement)
    (hs : st.attempt.val = b.val * (setting g A Φ).per + k.val ∧ bytes st.context.val = P.ctx P.run.party b.val) (x z : sign.Drawn) (hx : x.fixed = z.fixed)
    (hz : DrawnOk (setting g A Φ).l False z) :
    sign.steps.Pool.witness p K b st x k ⦃ bl pre path => Relation.blockOf bl = P.run.block (keyOf g A K) b.val ∧
      Relation.leafOf pre = P.leaf (setting g A Φ) b.val k.val (oneOf z) ∧ Relation.LeafOk pre ∧ text path = P.path cshake (setting g A Φ) b.val k.val ∧
      path.val.length < 2 ^ 10 ⦄ := by
  have w := w64.max
  have S := seeded h.run.2 ts
  obtain ⟨c1, c2⟩ := coin_lt h hb hk
  obtain ⟨k1, k2, k3⟩ := h.run.1.kept
  have pr := E.1.sizes.per
  have hd := depth_le E.1
  have m0 : p.run.listed.seeds.val.length = P.run.ask.L.blocks := by rw [← h.run.2.blocks.1, ← k1]; simp [strs]
  have m1 : p.run.listed.mu.val.length = P.run.ask.L.blocks := by rw [← h.run.2.blocks.2, ← h.run.1.mu.1]; simp
  have m2 : p.run.listed.e.val.length = P.run.ask.L.coins := by rw [← S.e, ← h.run.1.e.2]; simp
  have m3 : p.run.listed.leaves.val.length = P.run.ask.L.blocks := by rw [← S.leaves.1, ← k3]; simp [owned]
  have ea : (UScalar.cast .Usize st.attempt).val = b.val * (setting g A Φ).per + k.val := by rw [← hs.1]; scalar_tac
  unfold sign.steps.Pool.witness
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast .Usize st.attempt = a at ea
  refine spec_bind (vec_at _ b (by omega)) fun sd e1 => spec_bind (GlazeJoined.kappa_spec K fun v hv => ((E.2.2 h.key.1).kappa v hv).trans (by norm_num)) fun kp e2 =>
    spec_bind (vec_at _ a (by omega)) fun e e3 => spec_bind (vec_at _ b (by omega)) fun mu e4 => ?_
  refine spec_bind (Strings.Laws.pre x.fixed e mu (hx ▸ hz.2.1.1) (hx ▸ hz.2.1.2.1) (by have := hz.2.1.2.2.1; rw [hx]; omega) (by have := hz.2.1.2.2.2; rw [hx]; omega)
    fun y hy => ?_) fun pre ⟨e5, o5⟩ => spec_bind (vec_at _ b (by omega)) fun lv e6 => ?_
  · rcases List.mem_cons.1 hy with rfl | q
    exacts [h.run.1.e.1 _ (e3 ▸ List.getElem_mem _), h.run.1.mu.2 _ (e4 ▸ List.getElem_mem _) _ q]
  have el : P.run.leaves[b.val]! = bytes lv.val := by rw [← k3, e6]; exact at_map _ _ (by omega)
  have ll : lv.val.length = 48 * (setting g A Φ).per := by
    rw [← h.key.2.2.2.1, ← S.leaves.2 P.run.leaves[b.val]! (by rw [getElem!_pos P.run.leaves _ (by have := S.leaves.1; omega)]; exact List.getElem_mem _), el, bytes_length]
  refine spec_bind (Strings.Laws.shorts _) fun ds e7 => ?_
  rw [show lv.deref.length = _ from (congrArg List.length (deref_val lv)).trans ll, Nat.mul_div_cancel_left _ (by norm_num), deref_val] at e7
  have l7 : ds.val.length = (setting g A Φ).per := by simpa [cut] using e7.length_eq
  rw [GlazeJoined.Sign.per_eq] at l7 hk
  refine spec_bind (Strings.Laws.rootAndPath _ _ k (by simp) (by simp; omega) (by simp; omega)) ?_
  rintro ⟨_, path⟩ ⟨-, e8, l8⟩
  simp only [deref_val, shorts_front e7, to_slice_val, hs.2, Slice.length, alloc.vec.Vec.length, l7] at e8 l8
  refine spec_bind (Strings.Laws.packed _ (by simp; omega)) fun pk e9 => (spec_ok _).2 ⟨?_, ?_, o5, ?_, ?_⟩
  · rw [Relation.blockOf, hs.2, e2, Pool.Run.block, ← k1, Glaze.strs_index _ _ (by omega), e1]; rfl
  · rw [e5, Pool.leaf, ← ea, ← h.run.1.mu.1, ← h.run.1.e.2, at_map _ _ (by omega), at_map _ _ (by omega), ← e3, ← e4, hx]; rfl
  · rw [e9, deref_val, List.flatMap_def, e8, Pool.path, el]
  · have : ∀ l : List Digest, (l.flatMap front).length = l.length * 48 := fun l => GlazeJoined.Sign.flat_length _ _ _ (by simp [front])
    have := congrArg List.length e9
    simp only [text, bytes_length, deref_val, *] at this
    omega

/-- What Prove and Fix share. -/
theorem begun_runs (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.record ≠ none) {t T} (ht : TakenIs (setting g A Φ) P.run.ask.L t T)
    {α δ : Type} {k : sign.Called → relation.Statement → sign.steps.Taken → sign.Drawn → relation.Block × relation.Pre × Vec U8 → Result (core.result.Result α Abort)}
    {f : Called × Merged.Input × GlazeJoined.Drawn → Run δ} {S : α → δ → Prop}
    (hk : ∀ c C st t1 x X bl pre path, CalledIs (setting g A Φ) P.run.ask.L b.val c C → InputOk st → t1.seed = t.seed → x.radius.val = X.radius →
      bytes st.context.val = P.ctx P.run.party b.val → Relation.blockOf bl = P.run.block (keyOf g A K) b.val →
      Relation.leafOf pre = P.leaf (setting g A Φ) b.val C.attempt X → Relation.LeafOk pre → text path = P.path cshake (setting g A Φ) b.val C.attempt →
      path.val.length < 2 ^ 10 → Runs (k c st t1 x (bl, pre, path)) (f (C, input st, X)).run (Alike S)) :
    Runs (do
      let (r, t1) ← sign.steps.Pool.called p g b t
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue c =>
        let o ← sign.steps.Pool.statement p g b c p.run.place c.link
        let r1 ← core.option.Option.ok_or o error.Abort.State
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue st =>
          let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Drawn) t1.committed.drawn c.attempt
          let y ← sign.steps.Pool.witness p K b st x c.attempt
          k c st t1 x y
        | .Break e => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame error.Abort) e
      | .Break e => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame error.Abort) e)
      (P.begun cshake (setting g A Φ) b.val T >>= f).run (Alike S) := by
  have ts := tossed_of h.run.2 rcd
  obtain ⟨p1, p2⟩ := place_eq h
  unfold Pool.begun
  rw [bind_assoc]
  refine try_run (called_runs w64 E h b hb rcd ht) ?_ ?_
  swap
  · rintro ⟨r, t1⟩ e q
    obtain rfl : r = .Err e := alike_error q
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact Glaze.Runs.ok rfl
  rintro ⟨r, t1⟩ C q
  obtain ⟨c, rfl, hc, ek, es, x, mx, z, mz, f1, f2⟩ := alike_ok q
  obtain ⟨toss, et⟩ : ∃ toss, p.run.toss = some toss := by
    have := h.run.1.toss; revert this; cases p.run.toss <;> simp; exact fun c => ts c.symm
  have eT : P.toss = .ok (bytes toss.val) := by rw [Pool.toss, ← h.run.1.toss, et]; rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, eT, lift_ok, bind_assoc, run_option, pure_bind]
  have st := statement_runs w64 E h b p.run.place hb (p1 ▸ p2) hc c.link hc.link.1 et
  rw [hc.link.2, p1] at st
  refine Glaze.Runs.bind st ?_
  rintro _ _ - ⟨st, rfl, rfl, ok, a1, a2⟩
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok]
  have lx := List.getElem?_eq_some_iff.1 mx
  have lz := List.getElem?_eq_some_iff.1 mz
  have ek' : c.attempt.val = T.asked.k := hc.numbers.1.trans ek
  refine rb (vec_at _ c.attempt (ek' ▸ lx.1)) fun x' ex => ?_
  obtain rfl : x' = x := by rw [ex, ← lx.2]; simp only [ek']
  have eX : T.drawn[C.attempt]! = oneOf z := by rw [ek, ← ht.committed.1, at_map _ _ lz.1, lz.2]
  refine rb (witness_spec w64 E h b c.attempt hb ts (hc.numbers.1 ▸ hc.numbers.2.1) st ⟨hc.numbers.1 ▸ a1, a2⟩ x' z f1
    (ht.committed.2.2.1 z (lz.2 ▸ List.getElem_mem _))) ?_
  rintro ⟨bl, pre, path⟩ ⟨b1, b2, b3, b4, b5⟩
  rw [hc.numbers.1] at b2 b4
  rw [eX]
  exact hk c C st t1 x' _ bl pre path hc ok es (by rw [f2]; rfl) a2 b1 b2 b3 b4 b5

theorem caps_at (b : Usize) (hb : b.val < P.run.ask.L.blocks) (ts : P.run.toss ≠ none) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Vec U8))
    p.run.listed.caps b ⦃ v => P.run.caps[b.val]! = bytes v.deref.val ⦄ := by
  have m : p.run.listed.caps.val.length = P.run.ask.L.blocks := by rw [← (seeded h.run.2 ts).caps, ← h.run.1.kept.2.1]; simp [owned]
  refine spec_mono (vec_at _ b (by omega)) fun v ev => ?_
  rw [← h.run.1.kept.2.1, ev, deref_val]; exact at_map _ _ (by omega)
omit w64 E h in
theorem link_bytes (a : Fours) (w : Words a.val) : glaze_joined.wire.put_fps a.to_slice ⦃ r => text r = packF (List.ofFn (fourOf a)) ∧ r.val.length = 22 ⦄ :=
  spec_mono (GlazeJoined.put_fps_spec _ _ ⟨by rw [to_slice_val]; exact w, by rw [to_slice_val, four_list]⟩ (by simp)) fun r hr => ⟨hr.1, by simpa using hr.2⟩

theorem open_leaf_runs [Relation.Proves O] (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.record ≠ none) {t T}
    (ht : TakenIs (setting g A Φ) P.run.ask.L t T) {σ : Type} (fin : Called → σ) :
    Runs (sign.steps.Pool.open_leaf p g K b t) (P.begun cshake (setting g A Φ) b.val T >>= fun (c, s, x) => do
      let made ← (O.prove (P.run.block (keyOf g A K) b.val) s P.run.caps[b.val]! (P.leaf (setting g A Φ) b.val c.attempt x) x.radius T.coins : Option _)
      let proof ← (orElse made.toOption .Nobody : Except _ _)
      pure (packF (List.ofFn c.link) ++ (← P.differences c) ++ P.path cshake (setting g A Φ) b.val c.attempt ++ proof, fin c)).run
      (Alike fun r y => text r.2 = y.1 ∧ ∃ C, CalledIs (setting g A Φ) P.run.ask.L b.val r.1 C ∧ y.2 = fin C) := by
  have w := w64.max
  have ts := tossed_of h.run.2 rcd
  unfold sign.steps.Pool.open_leaf
  refine begun_runs w64 E h b hb rcd ht fun c C st t1 x X bl pre path hc ok es er _ b1 b2 b3 b4 b5 => ?_
  simp only [uncurry_apply_pair, zd, bind_tc_ok, lift, run_option, es]
  refine rb (caps_at w64 E h b hb ts) fun cap ec => ?_
  have pv := Relation.Proves.prove (O := O) st bl pre ok b3 cap.deref t.seed.val.deref x.radius (by simp [ht.coins.2])
  rw [b1, b2, ← ec, er, deref_val, show bytes t.seed.val.val = _ from ht.coins.1] at pv
  refine Glaze.Runs.bind pv fun r y _ q => ?_
  rcases made_some q with ⟨π, y, rfl, rfl, e1, l1⟩ | ⟨e, f, rfl, rfl⟩
  swap
  · simp only [core.result.Result.map_err, sign.steps.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once, bind_tc_ok, branch_err, residual]
    exact Glaze.Runs.ok rfl
  simp only [core.result.Result.map_err, bind_tc_ok, branch_ok, Except.toOption, else_some, lift_ok]
  refine rb (link_bytes _ hc.link.1) fun v ⟨g1, l2⟩ => try_run (differences_runs w64 h ts hc) (fun r y q => ?_) fun r e q => ?_
  swap
  · rw [alike_error q]; simp only [branch_err, bind_tc_ok, residual]; exact Glaze.Runs.ok rfl
  obtain ⟨df, rfl, e3, l3⟩ := alike_ok q
  rw [← e3, text, bytes_length] at l3
  rw [← e1, text, bytes_length] at l1
  simp only [branch_ok, bind_tc_ok, ct.open_slice]
  refine rb (extend_spec _ _ (by simp; omega)) fun o1 g2 => rb (extend_spec _ _ (by simp [g2]; omega)) fun o2 g3 =>
    rb (extend_spec _ _ (by simp [g2, g3]; omega)) fun o3 g4 => Glaze.Runs.ok ⟨?_, C, hc, rfl⟩
  rw [← hc.link.2, ← g1, ← e3, ← b4, ← e1]
  simp [text, g2, g3, g4]

theorem first_part_runs [Relation.Leaves] [Relation.Fixes O] [Tossed.Laws] (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.record ≠ none) {t T}
    (ht : TakenIs (setting g A Φ) P.run.ask.L t T) {σ : Type} (fin : Held O.Part → σ) :
    Runs (sign.tossed.Pool.first_part p g K b t) (P.begun cshake (setting g A Φ) b.val T >>= fun (c, s, x) => do
      let γ ← (Merged.coefficients cshake P.run.early s.context : Option _)
      let made ← (O.fix (P.run.block (keyOf g A K) b.val) s P.run.caps[b.val]! γ (P.leaf (setting g A Φ) b.val c.attempt x) x.radius T.coins : Option _)
      let part ← (orElse made.toOption .Nobody : Except _ _)
      pure (packF (List.ofFn c.link) ++ O.string part ++ (← P.differences c),
        fin ⟨c, part, Tossed.callSecret cshake s.context P.run.seeds[b.val]!, P.path cshake (setting g A Φ) b.val c.attempt⟩)).run
      (Alike fun r y => text r.2 = y.1 ∧ ∃ H, HeldIs (setting g A Φ) P.run.ask.L b.val O r.1 H ∧ y.2 = fin H) := by
  have w := w64.max
  have hS := SHORT_val
  have ts := tossed_of h.run.2 rcd
  unfold sign.tossed.Pool.first_part
  refine begun_runs w64 E h b hb rcd ht fun c C st t1 x X bl pre path hc ok es er _ b1 b2 b3 b4 b5 => ?_
  simp only [uncurry_apply_pair, zd, bind_tc_ok, lift, run_option, es]
  have co := Relation.Leaves.coefficients p.run.listed.early st.context.to_slice (by simp)
  rw [h.run.1.heard.2.2.1, to_slice_val] at co
  refine Glaze.Runs.bind co fun gm γ _ hγ => rb (caps_at w64 E h b hb ts) fun cap ec => ?_
  have pv := Relation.Fixes.fix (O := O) st bl pre gm.deref γ ok b3 (by rwa [deref_val]) cap.deref t.seed.val.deref x.radius (by simp [ht.coins.2])
  rw [b1, b2, ← ec, er, deref_val, show bytes t.seed.val.val = _ from ht.coins.1] at pv
  refine Glaze.Runs.bind pv fun r y _ q => ?_
  rcases made_some q with ⟨π, y, rfl, rfl, e1⟩ | ⟨e, f, rfl, rfl⟩
  swap
  · simp only [core.result.Result.map_err, sign.tossed.Pool.first_part.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once, bind_tc_ok, branch_err, residual]
    exact Glaze.Runs.ok rfl
  simp only [core.result.Result.map_err, bind_tc_ok, branch_ok, Except.toOption, else_some, lift_ok]
  refine rb (link_bytes _ hc.link.1) fun v ⟨g1, l2⟩ => rb (array_to _ _ (by simp [hS])) fun s5 e5 => rb (extend_spec _ _ (by simp [e5]; omega)) fun o1 g2 =>
    try_run (differences_runs w64 h ts hc) (fun r y q => ?_) fun r e q => ?_
  swap
  · rw [alike_error q]; simp only [branch_err, bind_tc_ok, residual]; exact Glaze.Runs.ok rfl
  obtain ⟨df, rfl, e3, l3⟩ := alike_ok q
  rw [← e3, text, bytes_length] at l3
  simp only [branch_ok, bind_tc_ok]
  refine rb (extend_spec _ _ (by simp [g2, e5]; omega)) fun o2 g3 => rb (Tossed.Laws.callSecret _ _ (by simp)) fun z ez =>
    Glaze.Runs.ok ⟨?_, _, ⟨hc, e1, ?_, b4, by rw [← b4, text, bytes_length]; exact b5⟩, rfl⟩
  · rw [← hc.link.2, ← g1, ← e3, ← short_front (Relation.Fixes.string _ _ e1)]
    simp [text, g2, g3, e5, front, hS, bytes_take]
  · rw [ez, to_slice_val, show bytes bl.seed.val = P.run.seeds[b.val]! from congrArg Merged.Block.seed b1]; rfl

theorem prove_runs [Relation.Proves O] (msg u : Slice U8) (hm : msg.length < 2 ^ 32) (hu : u.length < 2 ^ 32) :
    Runs (sign.steps.Pool.prove p g K msg u) (P.prove cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val)) (Gave O (setting g A Φ) (keyOf g A K)) := by
  unfold sign.steps.Pool.prove Pool.prove
  refine rb (spec_of (take_spec w64 E h msg u hm hu)) ?_
  rintro ⟨r, q⟩ hr
  cases e : P.take cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val) with
  | error x => rw [e] at hr; cases hr; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact refused h _
  | ok y =>
    obtain ⟨b, T, Q⟩ := y
    rw [e] at hr
    obtain ⟨b, t, rfl, rfl, ht, hq, er, hb, rcd⟩ := hr
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [← er] at ht rcd
    dsimp only at hq
    have ts := tossed_of hq.run.2 rcd
    simp only [after, keep]
    refine Glaze.Runs.map (open_leaf_runs w64 E hq b ((state_lt hq).2.1 hb) rcd ht fun C => (Q.wipe b.val).put b.val (.proved C)) fun r y _ k => spec_bind (Early.Laws.wipe b hq ts hb) fun u hu => ?_
    cases y with
    | error e => rw [alike_error k]; simp only [branch_err, bind_tc_ok, residual]; exact (spec_ok _).2 ⟨rfl, hu⟩
    | ok y =>
      obtain ⟨⟨c, out⟩, rfl, e1, X, hX, e2⟩ := alike_ok k
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (vec_mut _ b ((state_lt hu).1.1 hb)) ?_
      rintro ⟨_, back⟩ ⟨-, hv⟩
      exact (spec_ok _).2 ⟨congrArg Except.ok e1, e2 ▸ put hu _ _ _ _ (hv _) hX ts fun _ => rcd⟩
theorem fix_runs [Relation.Leaves] [Relation.Fixes O] [Tossed.Laws] (tz : P.run.ask.tossed) (msg u : Slice U8) (hm : msg.length < 2 ^ 32) (hu : u.length < 2 ^ 32) :
    Runs (sign.tossed.Pool.fix p g K msg u) (P.fix cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val)) (Gave O (setting g A Φ) (keyOf g A K)) := by
  unfold sign.tossed.Pool.fix Pool.fix
  refine rb (spec_of (take_spec w64 E h msg u hm hu)) ?_
  rintro ⟨r, q⟩ hr
  cases e : P.take cshake (setting g A Φ) (keyOf g A K) (bytes msg.val) (bytes u.val) with
  | error x => rw [e] at hr; cases hr; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact refused h _
  | ok y =>
    obtain ⟨b, T, Q⟩ := y
    rw [e] at hr
    obtain ⟨b, t, rfl, rfl, ht, hq, er, hb, rcd⟩ := hr
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [← er] at ht rcd tz
    dsimp only at hq
    have ts := tossed_of hq.run.2 rcd
    simp only [after, keep]
    refine Glaze.Runs.map (first_part_runs w64 E hq b ((state_lt hq).2.1 hb) rcd ht fun H => (Q.wipe b.val).put b.val (.fixed H)) fun r y _ k => spec_bind (Early.Laws.wipe b hq ts hb) fun u hu => ?_
    cases y with
    | error e => rw [alike_error k]; simp only [branch_err, bind_tc_ok, residual]; exact (spec_ok _).2 ⟨rfl, hu⟩
    | ok y =>
      obtain ⟨⟨c, out⟩, rfl, e1, X, hX, e2⟩ := alike_ok k
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (vec_mut _ b ((state_lt hu).1.1 hb)) ?_
      rintro ⟨_, back⟩ ⟨-, hv⟩
      exact (spec_ok _).2 ⟨congrArg Except.ok e1, e2 ▸ put hu _ _ _ _ (hv _) ⟨hX, tz⟩ ts fun _ => rcd⟩

end Refine.GlazeLasting.Late
