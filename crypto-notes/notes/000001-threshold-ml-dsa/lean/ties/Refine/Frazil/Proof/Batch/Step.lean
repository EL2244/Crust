import Refine.Frazil.Proof.Batch.Redrawn
import Refine.Frazil.Proof.Profile.Options
import Refine.Frazil.Proof.Draw
import Refine.SeedEngine.Proof.Setup.Start
/-! # A step and the start -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
open Refine.Frazil.Script renaming vec → toVec
variable [X : Ext]

/-- The work on sources that are drawn, after the gifts that follow Join. -/
theorem rest_spec {p : Profile} (sh : Share) (hp : p = sh.group.profile) (row : Loose p) (B : batch.Batch) (r : Run) (ho : Admits p B.order)
    {σ : Source} (hσ : σ.deg = deg p) (hd : σ.Drew p B.order B.drawn) (hL : Laid p B.order B.layout r.plan)
    (hT : Took p B.order B.layout r) (hl : Like r B.run) (hx : B.x.val.val.length < 2 ^ 30)
    (hme : sh.me.val < p.n.val ∧ (Redraws p → r.me = sh.me)) (hr : B.run = (if r.done.val = 0 then afterJoin p B.order sh B.layout B.drawn else []).foldl give r) :
    (do
      let bad ← if r.done = 1#usize then batch.Batch.odd B else ok false
      let y ← levers.Profile.pulls p levers.DRAWS
      let (B2, a) ← if y then (do
          let (a, B2) ← batch.levers.Batch.levered B p sh.me
          ok (B2, a)) else (do
          let s ← Profile.small p
          let (a, B2) ← batch.Batch.nonces B s.m
          ok (B2, a))
      let cf ← core.result.Result.Insts.CoreOpsTry.branch a
      match cf with
      | .Continue _ =>
        let (b, B3) ← batch.Batch.kits B2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch b
        match cf1 with
        | .Continue _ => if bad then ok (.Err .Test, B3) else ok (.Ok (), B3)
        | .Break residual =>
          let c ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
            (core.convert.FromSame seed_engine.Abort) residual
          ok (c, B3)
      | .Break residual =>
        let c ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
          (core.convert.FromSame seed_engine.Abort) residual
        ok (c, B2) : Result (core.result.Result Unit seed_engine.Abort × batch.Batch)) ⦃ res B' =>
      Like r B'.run ∧ B' = { worked sh B B.drawn r with run := B'.run } ∧
        if Refuses B.layout r then res = .Err .Test else res = .Ok () ∧ B'.run = (worked sh B B.drawn r).run ⦄ := by
  subst hp
  have bad : (if r.done = 1#usize then batch.Batch.odd B else ok false) ⦃ b => (b = true ↔ r.done.val = 1 ∧ OddIn r (allLifts B.layout)) ⦄ := by
    split
    · rename_i e
      refine spec_mono (all_odd_spec B fun l hl' s hs => ?_) fun b hb => by rw [hb, hl.odd, e]; simp
      rw [hl.publics, hT.room.2]
      exact (hL.lifts l hl').2 s (List.mem_append_left _ (by simpa using hs))
    · rename_i e
      have : r.done.val ≠ 1 := fun c => e (by scalar_tac)
      simp [this]
  step with bad as ⟨b, hb⟩
  rw [pulls_draws, bind_tc_ok]
  refine spec_bind (Pₘ := fun x => AfterNonces sh.group.profile B.order r B (dueNonces B.layout r) x.2 x.1) ?_ ?_
  · split
    · have c := of_decide_eq_true ‹_›
      step with levered_spec B sh.me row c ho hme.1 (hme.2 c) hL hT hl hx as ⟨a, B2, h2⟩
      exact h2
    · step with small_on row.toTabled as ⟨e, he⟩
      step with nonces_spec B e.m row (by simp_all) ho he.2.1 rfl hL hT hl hx as ⟨a, B2, h2⟩
      exact h2
  rintro ⟨B2, a⟩ ⟨l2, e2, h2⟩
  dsimp only at l2 e2 h2
  simp only [Std.uncurry_apply_pair]
  by_cases o2 : ∃ x ∈ dueNonces B.layout r, OddAt r x
  · rw [(if_pos o2).mp h2]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact ⟨l2, e2, (if_pos (.inr (.inl o2))).mpr rfl⟩
  obtain ⟨rfl, r2⟩ := (if_neg o2).mp h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have eD : B2.drawn = B.drawn := by rw [e2]
  step with kits_spec (o := B.order) B2 row (by rw [e2]) hσ (eD ▸ hd) hL hT l2 as ⟨c, B3, h3⟩
  obtain ⟨l3, e3, h3⟩ := h3
  have e3' : B3 = { worked sh B B.drawn r with run := B3.run } := by rw [e3]; rw [e2]; rfl
  by_cases o3 : ∃ x ∈ dueKits B.layout r, OddIn r (ofKits x.1)
  · rw [(if_pos o3).mp h3]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact ⟨l3, e3', (if_pos (.inr (.inr o3))).mpr rfl⟩
  obtain ⟨rfl, r3⟩ := (if_neg o3).mp h3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  split
  · rename_i t
    exact (spec_ok _).2 ⟨l3, e3', (if_pos (.inl (hb.1 t))).mpr rfl⟩
  · rename_i t
    have no : ¬ Refuses B.layout r := fun h => h.elim (fun h => t (hb.2 h)) fun h => h.elim o2 o3
    refine (spec_ok _).2 ⟨l3, e3', (if_neg no).mpr ⟨rfl, ?_⟩⟩
    rw [r3, r2, hr, eD, worked, if_neg no, gifts, List.foldl_append, List.foldl_append]

theorem steps_holds : Steps := by
  intro aes R sh k B reply a r p hs hk hf ho e hme
  have row : Loose p := hs.group.row
  unfold batch.Batch.step
  cases a with
  | Err x => simp [e, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  | Ok _ =>
    intro hL hT hD hx
    have work : batch.Batch.work { B with run := r } sh k ⦃ res B' => ∃ d, (if r.done.val = 0 then
        (ofBatch aes k (bytes r.rid.val)).Drew p B.order d else d = B.drawn) ∧ Drawn p k.me.val (worked sh B d r) ∧ Like r B'.run ∧
        B' = { worked sh B d r with run := B'.run } ∧
        if Refuses B.layout r then res = .Err .Test else res = .Ok () ∧ B'.run = (worked sh B d r).run ⦄ := by
      unfold batch.Batch.work Run.impl.done Run.impl.rid
      simp only [bind_tc_ok]
      by_cases h0 : r.done.val = 0
      · simp only [if_pos (show r.done = 0#usize by scalar_tac), bind_assoc_eq]
        step with draws_holds X aes R k p B.order r.rid B.without hk row hf ho as ⟨d, hd⟩
        step with begin_spec { B with run := r, drawn := d } sh hs rfl (σ := ofBatch aes k (bytes r.rid.val)) hf.deg hd hL hT h0 as ⟨B1, l1, e1⟩
        subst e1
        step with fixed_spec p as ⟨fx, hfx⟩
        rw [if_neg (mt hfx.1 row.loose), bind_tc_ok]
        refine spec_mono (rest_spec sh rfl row _ r ho (σ := ofBatch aes k (bytes r.rid.val)) hf.deg hd hL hT l1 hx ⟨hs.me, hme⟩ (by rw [if_pos h0])) ?_
        rintro ⟨res, B'⟩ h
        exact ⟨d, (if_pos h0).mpr hd, ⟨ofBatch aes k (bytes r.rid.val), hf.deg, rfl, hd⟩, h⟩
      · simp only [if_neg (show ¬ r.done = 0#usize by scalar_tac), bind_tc_ok]
        obtain ⟨σ, s1, s2, s3⟩ := hD h0
        refine spec_mono (rest_spec sh rfl row { B with run := r } r ho s1 s3 hL hT (.refl r) hx ⟨hs.me, hme⟩ (by rw [if_neg h0]; rfl)) ?_
        rintro ⟨res, B'⟩ h
        exact ⟨B.drawn, (if_neg h0).mpr rfl, ⟨σ, s1, s2, s3⟩, h⟩
    obtain ⟨⟨res, B'⟩, ew, d, h1, h2, l, eB, h3⟩ := spec_imp_exists work
    refine ⟨d, h1, h2, ?_⟩
    simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, batch.Batch.checked, ew, uncurry_apply_pair]
    by_cases no : Refuses B.layout r
    · obtain ⟨r', es, er⟩ := spec_imp_exists (stop_spec B'.run (l.rest.2.2.trans hT.loose))
      rw [(if_pos no).mp h3, if_pos no]
      simp only [core.result.Result.is_err, bind_tc_ok, if_true, es, passed_on, uncurry_apply_pair]
      rw [er, l.stopped, eB]
      simp only [worked, if_pos no]
    · obtain ⟨rfl, er⟩ := (if_neg no).mp h3
      have eW : B' = worked sh B d r := by rw [eB, er]
      rw [if_neg no, eW]
      simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, uncurry_apply_pair]
      rfl

theorem starts_holds : Starts := by
  intro _ sh k salt q held o ⟨w, w'⟩ row
  unfold batch.Batch.start
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (asked_on row q.body.deref)
  rw [Rust.deref_val] at hy
  simp only [Std.uncurry_apply_pair, ey, bind_tc_ok]
  generalize asked sh.group.profile (bytes q.body.val) = z at hy
  rcases y with ⟨p, body⟩ | e <;> rcases z with e' | ⟨p', body'⟩ <;> try exact hy.elim
  swap
  · obtain rfl : e = e' := hy
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
  obtain ⟨rfl, -, rfl⟩ : p = p' ∧ Tabled p ∧ bytes body.val = body' := hy
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
  refine bind_congr (m := Result) fun x => ?_
  rcases x with ⟨L, G⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  obtain ⟨v, ev, hv, -⟩ := spec_imp_exists (order_encode_spec o)
  have ne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 q.kid sh.group.kid = ok (decide (q.kid ≠ sh.group.kid)) := by
    obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 q.kid.to_slice
      sh.group.kid.to_slice fun x y => by simp)
    have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 q.kid sh.group.kid = ok r := by
      rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
    have same : q.kid.to_slice = sh.group.kid.to_slice ↔ q.kid = sh.group.kid := by
      rw [Slice.eq_iff, to_slice_val, to_slice_val]
      exact ⟨Aeneas.Std.Array.ext _ _, fun h => by rw [h]⟩
    simp only [core.array.equality.PartialEqArray.ne, e', bind_tc_ok, h, same, ne_eq]
  have ne' : Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global core.cmp.PartialEqU8 body v = ok (decide (body.val ≠ v.val)) := by
    unfold Shared0Slice.Insts.CoreCmpPartialEqVec.ne core.cmp.sameList
    split
    · rw [core.cmp.listEq_lawful _ (fun x y => by simp), bind_tc_ok]; simp
    · next h => rw [bind_tc_ok, decide_eq_true (show body.val ≠ v.val from fun e => h (by rw [e]))]; rfl
  simp only [ne, bind_tc_ok, ev, ne', ← hv, bytes_inj]
  by_cases a : q.kid = sh.group.kid
  swap
  · simp [a]
  by_cases b : k.me = sh.me
  swap
  · simp [a, b]
  by_cases c : body.val = v.val
  swap
  · simp [a, b, c]
  simp only [a, b, c, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, bne_self_eq_false, and_self, if_true]
  refine bind_congr (m := Result) fun x => ?_
  rcases x with ⟨r, out⟩ | e
  · simp [core.result.Result.Insts.CoreOpsTry.branch, draw.Drawn.Insts.CoreDefaultDefault.default, zeroize.Zeroizing.new, toVec_nil,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]

end Refine.Frazil.Batch
