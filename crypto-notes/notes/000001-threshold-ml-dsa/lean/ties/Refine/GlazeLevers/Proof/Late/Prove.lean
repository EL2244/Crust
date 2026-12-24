import Refine.GlazeLevers.Proof.Late.Called
import Refine.GlazeLevers.Proof.Late.Loops
/-! # Prove -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite frame Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Late
open Common (Bytes)
open Glaze (F Four Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs two)
open GlazeJoined (Words Fours Digest Key cut packF unpackF keyOf setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
open _root_.Refine.GlazeLevers.Sign
open GlazeLasting.Sign (View Asked Taken Run Premises orElse after keep readCall)
open glaze_lasting.error (Abort)
open _root_.Refine.GlazeLasting.Relation (Short)
open GlazeSamples.Score (input InputOk)
open Strings (front)
open MoulinUnaided.Wire (Holding)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem link_bytes (a : Fours) (w : Words a.val) : glaze_joined.wire.put_fps a.to_slice ⦃ r => text r = packF (List.ofFn (fourOf a)) ∧ r.val.length = 22 ⦄ :=
  spec_mono (GlazeJoined.put_fps_spec _ _ ⟨by rw [to_slice_val]; exact w, by rw [to_slice_val, four_list]⟩ (by simp)) fun r hr => ⟨hr.1, by simpa using hr.2⟩

variable [Ext] [Early.Laws] [Strings.Laws] [Pool.Starts] {O : GlazeSamples.Prover.Fns} [GlazeSamples.Prover.Laws O] [Beside.Laws] [Load.Laws] [Lanes.Laws] [Program.Laws] [Pool.Requests] [Streams.Laws] [Session.Base]
theorem differences_runs (w64 : Words64) {Γ κ p} {P : Pool} (h : PoolIs Γ κ p P) (ts : P.run.toss ≠ none) {b c C} (hc : CalledIs Γ P.run.ask.L b c C) :
    Runs (sign.steps.Pool.differences p c) (P.differences C).run (Alike fun v y => text v = y ∧ y.length < 2 ^ 20) := by
  have w := w64.max
  obtain ⟨σ, m, e1, -⟩ := (seeded h.run.2 ts).session
  have rs := h.run.1.session
  have f := fits h
  rw [m] at rs
  obtain ⟨s, es, hs⟩ : ∃ s, p.run.session = some s ∧ SessionIs s σ := by revert rs; cases p.run.session <;> simp
  have ls : 256 * P.run.ask.L.samples ≤ σ.slots.length := by rw [hs.fine.lasting.2.2.1, e1]; rfl
  unfold sign.steps.Pool.differences Pool.differences
  rw [m, else_some, lift_ok]
  simp only [core.option.Option.as_ref, es, core.option.Option.ok_or, bind_tc_ok, branch_ok, lift]
  refine rb (Session.Base.slots hs) fun sl e2 => rb (Lanes.Laws.shares f hc.lanes.1 e2 ls) fun sh e3 => ?_
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut,
    bind_tc_ok, uncurry_apply_pair, ct.open_slice]
  have pad := Streams.Laws.add_zero_p (Array.make 1#usize [c.first.to_slice]).to_slice sh.slice hs.pairs spells_difference ⟨by simp, by simp⟩ e3
  rw [show parts _ = [C.first] by simp [parts, hc.strings.2.2]] at pad
  rw [map_option]
  have := h.run.good.squares_le
  refine Glaze.Runs.map pad fun r y _ ⟨e4, l4⟩ => spec_bind (MoulinUnaided.Wire.write_values_p (v := y) (by rw [deref_val]; exact e4) (by rw [l4, Lanes.shares_length]; omega)) fun v ev =>
    (spec_ok _).2 ⟨ev, ?_⟩
  simp only [MoulinUnaided.Wire.packMod, MoulinUnaided.Wire.pack, List.length_ofFn, List.length_map, l4, Lanes.shares_length,
    show MoulinUnaided.Wire.bitsOf Moulin.P = 44 from MoulinUnaided.Wire.clog_p]
  omega

variable (w64 : Words64) {g : glaze_joined.keys.Group} {A Φ} {K : glaze_joined.keys.Key} {p : sign.Pool} {P : Pool} (E : Premises g A Φ K)
  (h : PoolIs (setting g A Φ) (keyOf g A K) p P) {L l} (hL : IsLoaded L l) (on : P.run.On l) (inside : ∀ j ∈ P.run.ask.set, j < l.store.n)
include w64 E h hL on inside
omit w64 E in
theorem toward_facts (ts : P.run.toss ≠ none) {n : ℕ} (hn : n = (setting g A Φ).T - 1) (tn : n + 1 ≤ P.run.size) {tw : List (Std.Array Usize 2#usize)}
    (e : tw.map (fun y => (y.val[0]!.val, y.val[1]!.val)) = (List.range n).map fun i =>
      let j := P.run.ask.set[(P.run.place + 1 + i) % P.run.size]!; (j, if l.store.party < j then j - 1 else j)) :
    tw.length = n ∧ (∀ y ∈ tw, y.val[0]!.val < 2 ^ 20 ∧ y.val[1]!.val < l.store.partners.length) ∧
      (tw.map fun y => (y.val[0]!.val, l.store.partners[y.val[1]!.val]!)) =
        (P.later (setting g A Φ)).map fun j => (P.run.ask.set[j]!, l.partner P.run.ask.set[j]!) := by
  refine ⟨by simpa using congrArg List.length e, fun y hy => ?_, ?_⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hy)
    have hi := List.mem_range.1 hi
    obtain ⟨q1, -, q3⟩ := partner_of h hL on ts inside (Nat.mod_lt (P.run.place + 1 + i) (by omega)) (later_ne (place_eq h).2 (by omega))
    have := hL.store.fine.counts
    obtain ⟨e0, e1⟩ := Prod.mk.inj e
    exact ⟨by omega, e1 ▸ q3⟩
  · have := congrArg (List.map fun y : ℕ × ℕ => (y.1, l.store.partners[y.2]!)) e
    rw [List.map_map, List.map_map] at this
    rw [Pool.later, ← hn, List.map_map]; exact this
theorem proof_runs (b n : Usize) (hb : b.val < P.run.ask.L.blocks) (ts : P.run.toss ≠ none) (hn : n.val = (setting g A Φ).T - 1) (t : sign.steps.Taken)
    (hk : t.asked.k.val < (setting g A Φ).per) (st : glaze_lasting_samples.relation.Statement) (ok : InputOk st ∧ (input st).Short)
    (hs : st.attempt.val = b.val * (setting g A Φ).per + t.asked.k.val ∧ bytes st.context.val = P.ctx P.run.party b.val) {x} (z : sign.Drawn)
    (mx : t.committed.drawn.val[t.asked.k.val]? = some x) (hx : x.fixed = z.fixed ∧ x.radius = z.radius) (hz : DrawnOk (setting g A Φ).l False z)
    (lc : t.seed.val.length = 32) :
    Runs (sign.steps.Pool.proof p K L b st t n) (P.proof cshake O (setting g A Φ) (keyOf g A K) l b.val (input st) t.asked.k.val (oneOf z) (text t.seed.val)).run
      (Alike fun v y => text v = y ∧ v.val.length < 2 ^ 22) := by
  have w := w64.max
  have S := seeded h.run.2 ts
  obtain ⟨s1, s2, s3, s4⟩ := size_eq h
  obtain ⟨p1, p2⟩ := place_eq h
  obtain ⟨c1, c2⟩ := coin_lt h hb hk
  obtain ⟨k1, k3⟩ := h.run.1.kept
  obtain ⟨s, σ, es, eσ, hσ, -, sz, -⟩ := session_at h ts
  have pr := E.1.sizes.per
  have sg := E.1.sizes.signers
  have hd := depth_le E.1
  have tn : n.val + 1 ≤ P.run.size := by rw [hn, s2]; show g.row.core.t.val - 1 + 1 ≤ g.row.core.signers.val; omega
  have m1 : p.run.listed.mu.val.length = P.run.ask.L.blocks := by rw [← h.run.2.blocks.2.1, ← h.run.1.mu.1]; simp
  have m2 : p.run.listed.e.val.length = P.run.ask.L.coins := by rw [← S.e, ← h.run.1.e.2]; simp
  have m3 : p.run.listed.leaves.val.length = P.run.ask.L.blocks := by rw [← S.leaves.1, ← k3]; simp [owned]
  have ea : (UScalar.cast .Usize st.attempt).val = b.val * (setting g A Φ).per + t.asked.k.val := by rw [← hs.1]; scalar_tac
  have lx := List.getElem?_eq_some_iff.1 mx
  unfold sign.steps.Pool.proof Pool.proof
  rw [eσ, else_some, lift_ok, run_option]
  refine rb (vec_at _ _ lx.1) fun x' ex => ?_
  obtain rfl : x' = x := ex.trans lx.2
  simp only [core.option.Option.as_ref, es, core.option.Option.ok_or, lift, bind_tc_ok, branch_ok, kd, zd,
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref]
  generalize UScalar.cast .Usize st.attempt = a at ea
  refine rb (vec_at _ a (by omega)) fun e e3 => rb (vec_at _ b (by omega)) fun mu e4 => ?_
  refine rb (Strings.Laws.pre x'.fixed e mu (hx.1 ▸ hz.2.1.1) (hx.1 ▸ hz.2.1.2.1) (by have := hz.2.1.2.2.1; rw [hx.1]; omega)
    (by have := hz.2.1.2.2.2; rw [hx.1]; omega) fun y hy => ?_) fun pre ⟨e5, o5⟩ => rb (vec_at _ b (by omega)) fun lv e6 => ?_
  · rcases List.mem_cons.1 hy with rfl | q
    exacts [h.run.1.e.1 _ (e3 ▸ List.getElem_mem _), h.run.1.mu.2 _ (e4 ▸ List.getElem_mem _) _ q]
  have el : P.run.leaves[b.val]! = bytes lv.val := by rw [← k3, e6]; exact at_map _ _ (by omega)
  have ll : lv.val.length = 48 * (setting g A Φ).per := by
    rw [← h.key.2.2.2.1, ← S.leaves.2 P.run.leaves[b.val]! (by rw [getElem!_pos P.run.leaves _ (by have := S.leaves.1; omega)]; exact List.getElem_mem _), el, bytes_length]
  refine rb (Strings.Laws.shorts _) fun ds e7 => ?_
  rw [show lv.deref.length = _ from (congrArg List.length (deref_val lv)).trans ll, Nat.mul_div_cancel_left _ (by norm_num), deref_val] at e7
  have l7 : ds.val.length = (setting g A Φ).per := by simpa [cut] using e7.length_eq
  rw [GlazeJoined.Sign.per_eq] at l7 hk
  refine rb (Strings.Laws.rootAndPath _ _ t.asked.k (by simp) (by simp; omega) (by simp; omega)) ?_
  rintro ⟨_, path⟩ ⟨-, e8, l8⟩
  simp only [deref_val, shorts_front e7, to_slice_val, hs.2, Slice.length, alloc.vec.Vec.length, l7] at e8 l8
  refine rb (toward_spec _ _ _ n (by simp; omega)) fun tw e10 => rb (Pool.Starts.places K.id b h.run hL) fun pl e11 =>
    rb (Pool.Starts.block K (keyOf g A K).nonce b h.run (fun v hv => ((E.2.2 h.key.1).kappa v hv).trans (by norm_num)) hb) fun bl e12 =>
    rb (Strings.Laws.packed _ (by simp; omega)) fun pk e9 => ?_
  simp only [deref_val, set_eq h, s1, p1, hL.store.numbers.1] at e10
  have lp : pk.val.length < 2 ^ 10 := by
    have : ∀ l : List Digest, (l.flatMap front).length = l.length * 48 := fun l => GlazeJoined.Sign.flat_length _ _ _ (by simp [front])
    have := congrArg List.length e9
    simp only [text, bytes_length, deref_val, *] at this
    omega
  obtain ⟨lt, each, q3⟩ := toward_facts h hL on inside ts hn tn e10
  have pv := GlazeSamples.Prover.Laws.prove (O := O) st bl pre x'.radius pk.deref t.seed.val.deref tw.deref L.store.provers.deref ok.1 ok.2 e11
    (show GlazeSamples.Prover.Own L.store.own.deref l.store.own from ⟨by simpa using hL.store.own, hL.store.fine.own⟩) o5 (by simp; omega) (by simp [lc])
    (by simpa using hL.store.provers) (fun y hy => (hL.store.fine.parts y hy).1) (by simp; omega) (by simpa using each)
  have q1 : Relation.leafOf pre = P.leaf (setting g A Φ) b.val t.asked.k.val (oneOf z) := by
    rw [e5, Pool.leaf, ← ea, ← h.run.1.mu.1, ← h.run.1.e.2, at_map _ _ (by omega), at_map _ _ (by omega), ← e3, ← e4, hx.1]; rfl
  have q2 : bytes pk.val = P.path cshake (setting g A Φ) b.val t.asked.k.val := by rw [← text, e9, deref_val, List.flatMap_def, e8, Pool.path, el]
  rw [show GlazeSamples.Prover.blockOf bl = P.run.block (keyOf g A K) b.val from e12, q1, deref_val, deref_val, deref_val, q2, q3, show x'.radius.val = (oneOf z).radius from congrArg IScalar.val hx.2] at pv
  refine Glaze.Runs.bind pv fun r y _ q => ?_
  rcases made_some q with ⟨π, y, rfl, rfl, e1, e2, e3, l1, l2, l3⟩ | ⟨e, f, rfl, rfl⟩
  swap
  · simp only [core.result.Result.map_err, sign.steps.Pool.proof.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once, bind_tc_ok, branch_err, residual]
    exact Glaze.Runs.ok rfl
  simp only [core.result.Result.map_err, bind_tc_ok, branch_ok, Except.toOption, else_some, lift_ok]
  have lh : π.handed.val.length = n.val := by rw [← lt, ← e3] at *; simpa [owned] using l2
  refine rb (add_handed_spec _ hσ.pairs _ _ _ π.handed.deref ⟨by rw [← Sess.size, sz, ← s1]; simp, by simp; omega, by omega,
    by rw [← bytes_length, ← text, e1]; exact l1, by simp; omega, by rw [deref_val, e3]; exact l3⟩) fun o ⟨lo, eo⟩ => Glaze.Runs.ok ⟨?_, lo⟩
  rw [eo, e1, deref_val, e2, e3, lh, p1, Pool.later, ← hn]
  simp [s1]

theorem open_leaf_runs (b : Usize) (hb : b.val < P.run.ask.L.blocks) (rcd : P.run.ready[b.val]! ≠ none) {t T}
    (ht : TakenIs (setting g A Φ) P.run.ask.L t T) {σ : Type} (fin : Called → σ) :
    Runs (sign.steps.Pool.open_leaf p g K L b t) (P.begun cshake (setting g A Φ) b.val T >>= fun (c, s, x) => do
      let proof ← P.proof cshake O (setting g A Φ) (keyOf g A K) l b.val s c.attempt x T.coins
      pure (packF (List.ofFn c.link) ++ (← P.differences c) ++ proof, fin c)).run
      (Alike fun r y => text r.2 = y.1 ∧ ∃ C, CalledIs (setting g A Φ) P.run.ask.L b.val r.1 C ∧ y.2 = fin C) := by
  have w := w64.max
  have ts := tossed_of h.run.2 rcd
  have sg := E.1.sizes.signers
  obtain ⟨p1, p2⟩ := place_eq h
  unfold sign.steps.Pool.open_leaf Pool.begun
  rw [bind_assoc]
  refine try_run (called_runs w64 E h b hb rcd ht) ?_ ?_
  swap
  · rintro ⟨r, t1⟩ e q
    obtain rfl : r = .Err e := alike_error q
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual]; exact Glaze.Runs.ok rfl
  rintro ⟨r, t1⟩ C q
  obtain ⟨c, rfl, hc, ek, ⟨es, ea⟩, x, mx, z, mz, f1, f2⟩ := alike_ok q
  obtain ⟨toss, et, eT⟩ := toss_at h ts
  obtain ⟨rc, last, ρ, er, eρ, -⟩ := ready_at h b hb rcd
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, eT, eρ, lift_ok, bind_assoc, run_option, pure_bind]
  have st := statement_runs w64 E h b p.run.place hb (p1 ▸ p2) hc c.link hc.link.1 et er
  rw [hc.link.2, p1] at st
  refine Glaze.Runs.bind st ?_
  rintro _ _ - ⟨st, rfl, rfl, ok, a1, a2⟩
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, gd]
  dsimp only at es ea mx
  have lz := List.getElem?_eq_some_iff.1 mz
  have ek' : t1.asked.k.val = C.attempt := by rw [ek, ← ht.asked, ea]; rfl
  have eX : T.drawn[C.attempt]! = oneOf z := by rw [ek, ← ht.committed.1, at_map _ _ lz.1, lz.2]
  refine rb (Usize.sub_spec (by scalar_tac)) fun n en => ?_
  have pf := proof_runs (O := O) w64 E h hL on inside b n hb ts (by show _ = g.row.core.t.val - 1; scalar_tac) t1 (ek' ▸ hc.numbers.2.1) st ok ⟨ek' ▸ a1, a2⟩ z
    (by rw [ek', ek]; exact mx) ⟨f1, f2⟩ (ht.committed.2.2.1 z (lz.2 ▸ List.getElem_mem _)) (es ▸ ht.coins.2)
  rw [ek', es, ht.coins.1, ← eX] at pf
  refine try_run pf (fun r y q => ?_) fun r e q => ?_
  swap
  · rw [alike_error q]; simp only [branch_err, bind_tc_ok, residual]; exact Glaze.Runs.ok rfl
  obtain ⟨π, rfl, e1, l1⟩ := alike_ok q
  simp only [branch_ok, bind_tc_ok, lift]
  refine rb (link_bytes _ hc.link.1) fun v ⟨g1, l2⟩ => try_run (differences_runs w64 h ts hc) (fun r y q => ?_) fun r e q => ?_
  swap
  · rw [alike_error q]; simp only [branch_err, bind_tc_ok, residual]; exact Glaze.Runs.ok rfl
  obtain ⟨df, rfl, e3, l3⟩ := alike_ok q
  rw [← e3, text, bytes_length] at l3
  simp only [branch_ok, bind_tc_ok, ct.open_slice]
  refine rb (extend_spec _ _ (by simp; omega)) fun o1 g2 => rb (extend_spec _ _ (by simp [g2]; omega)) fun o2 g3 => Glaze.Runs.ok ⟨?_, C, hc, rfl⟩
  rw [← hc.link.2, ← g1, ← e3, ← e1]
  simp [text, g2, g3]

theorem prove_runs (msg u : Slice U8) (hm : msg.length < 2 ^ 32) (hu : u.length < 2 ^ 32) :
    Runs (sign.steps.Pool.prove p g K L msg u) (P.prove cshake O (setting g A Φ) (keyOf g A K) l (bytes msg.val) (bytes u.val)) (Gave (setting g A Φ) (keyOf g A K)) := by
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
    rw [← er] at ht rcd on inside
    dsimp only at hq
    have ts := tossed_of hq.run.2 rcd
    simp only [after, keep]
    refine Glaze.Runs.map (open_leaf_runs w64 E hq hL on inside b ((state_lt hq).2.1 hb) rcd ht fun C => (Q.wipe b.val).put b.val (.proved C)) fun r y _ k => spec_bind (Early.Laws.wipe b hq ts hb) fun u hu => ?_
    cases y with
    | error e => rw [alike_error k]; simp only [branch_err, bind_tc_ok, residual]; exact (spec_ok _).2 ⟨rfl, hu⟩
    | ok y =>
      obtain ⟨⟨c, out⟩, rfl, e1, X, hX, e2⟩ := alike_ok k
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (vec_mut _ b ((state_lt hu).1.1 hb)) ?_
      rintro ⟨_, back⟩ ⟨-, hv⟩
      exact (spec_ok _).2 ⟨congrArg Except.ok e1, e2 ▸ put hu _ _ _ _ (hv _) hX ts fun _ => rcd⟩

end Refine.GlazeLevers.Late
