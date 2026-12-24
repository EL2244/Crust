import Refine.MoulinMajorityFull.Proof.PartyRefRunsAdv
open Common Rust
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical Aeneas.Std.WP
namespace RefRuns
variable (X : MoulinMajority.Rust.Ext)

set_option maxHeartbeats 2000000 in
theorem refcalls_filter_two {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = false) :
    ∀ l : List α, (l.filter p).length + (l.filter q).length ≤ l.length
  | [] => by simp
  | x :: l => by
    have := refcalls_filter_two p q h l
    by_cases hp : p x = true
    · have hq := h x hp
      simp only [List.filter_cons, hp, hq, if_true, Bool.false_eq_true, if_false, List.length_cons]; omega
    · by_cases hq : q x = true
      · simp only [List.filter_cons, hp, hq, if_true, Bool.false_eq_true, if_false, List.length_cons]; omega
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, if_false, List.length_cons]; omega

theorem refcalls_remove_len {V : Type}
    (m : alloc.collections.btree.map.BTreeMap participant.Run V Global)
    (hm : @Map.Rises _ _ Rel.runOrder m.items) (k : participant.Run) :
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket participant.Run)
      Run.Insts.CoreCmpOrd Run.Insts.CoreCmpOrd m k ⦃ r => r.2.items.length ≤ m.items.length ⦄ := by
  unfold alloc.collections.btree.map.BTreeMap.remove
  rw [@Map.at_eq _ _ _ Rel.runOrder _ (fun _ => rfl) _ Rel.run_cmp m hm k]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, spec_ok, List.length_append]
  refine refcalls_filter_two _ _ (fun x hx => ?_) m.items
  simp only [decide_eq_true_eq] at hx ⊢
  exact @decide_eq_false _ (_) (not_lt.2 (le_of_lt hx))

set_option maxHeartbeats 2000000 in
theorem refcalls_from_end (e : End) : error.Error.Insts.CoreConvertFromEnd.from e ⦃ _ => True ⦄ := by
  unfold error.Error.Insts.CoreConvertFromEnd.from
  rcases e with t | _ | _ | _ | _ | _ | _
  · cases t <;> exact (spec_ok _).2 trivial
  all_goals exact (spec_ok _).2 trivial

set_option maxHeartbeats 2000000 in
theorem begin_ref (hf : DutyFun X) {p : Participant} {q : QM} (hp : MIs X p q) (b : Option participant.Run)
    {d : runs.Duty} {qd : DutyQ batch.Ready signing.Signing} (hd : Parts.DutyIs X qd d)
    (hn : p.waiting.items.length ≤ Usize.max)
    {y : ℕ × Except EndQ StepQ × QM} (hq : q.begin (Parts.run X) (b.map Rel.num) { duty := qd } = .ok y) :
    (haveI := X; Participant.begin p b ⟨{ duty := @host.ChainDone.runOn X d }, false⟩)
      ⦃ y' => ResIs (fun rs s => Rel.num rs.1 = y.1 ∧ StepIs rs.2 s) y'.1 y.2.1 ∧ MIs X y'.2 y.2.2 ⦄ := by
  unfold PartyQ.begin at hq
  split at hq
  · next hlt =>
    rw [map_eq_pure_bind] at hq
    obtain ⟨x, hx, hy⟩ := okKeeps_bind_eq hq
    have hy' := (Result.ok_injective hy).symm
    subst hy'
    have hps : UScalar.val p.started = q.started := hp.started
    unfold Participant.begin
    refine spec_bind (U64.add_spec (x := p.started) (y := 1#u64) (by scalar_tac)) fun i hi => ?_
    have hi' : Rel.num i = q.started + 1 := by simp [Rel.num, hi, hps]
    simp only [Aeneas.Std.lift, bind_tc_ok]
    have hp' : MIs X { p with started := i } { q with started := q.started + 1 } := { hp with started := hi' }
    have hc : ChainLike X ⟨{ duty := @host.ChainDone.runOn X d }, false⟩ { duty := qd } := ⟨d, hd, rfl, rfl⟩
    have hr : Rel.num (core.option.Option.unwrap_or b i) = (b.map Rel.num).getD (q.started + 1) := by
      cases b <;> simp [core.option.Option.unwrap_or, hi']
    refine spec_bind (advance_ref X hf hp' i _ hc none (by simp) 1#usize hn (by rw [hi', hr]; simpa using hx)) fun z hz => ?_
    obtain ⟨r1, p1⟩ := z
    obtain ⟨hr1, hm1⟩ := hz
    cases r1 with
    | Ok s =>
      cases hxe : x.1 with
      | ok s' =>
        rw [hxe] at hr1
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
        exact ⟨⟨hi', hr1⟩, hm1⟩
      | error e => rw [hxe] at hr1; exact absurd hr1 (by simp [ResIs])
    | Err e =>
      cases hxe : x.1 with
      | ok s' => rw [hxe] at hr1; exact absurd hr1 (by simp [ResIs])
      | error e' =>
        rw [hxe] at hr1
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨hr1, hm1⟩
  · exact absurd hq Aeneas.Std.fail_not_ok

set_option maxHeartbeats 2000000 in
theorem step_ref (hf : DutyFun X) {p : Participant} {q : QM} (hp : MIs X p q) (r : participant.Run) (reply : link.Reply)
    (hn : p.waiting.items.length ≤ Usize.max)
    {y : Except EndQ StepQ × QM}
    (hq : q.step (Parts.run X) (Rel.num r) (bytes reply.common.val.val, bytes reply.private.val, reply.round.val) = .ok y) :
    (haveI := X; Participant.step p r reply) ⦃ y' => ResIs StepIs y'.1 y.1 ∧ MIs X y'.2 y.2 ⦄ := by
  unfold Participant.step
  refine spec_bind (refruns_spec_and (sound_ref X hp) (@sound_len X p)) fun y1 hy1 => ?_
  obtain ⟨r1, p1⟩ := y1
  obtain ⟨⟨hr1, hm1⟩, hlen1⟩ := hy1
  unfold PartyQ.step at hq
  generalize q.sound = qs at hq hr1 hm1
  obtain ⟨e, q1⟩ := qs
  cases e with
  | error ex =>
    have := Result.ok_injective hq; subst this
    cases r1 with
    | Ok u => exact absurd hr1 (by simp [ResIs])
    | Err e' =>
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
        spec_ok]
      exact ⟨hr1, hm1⟩
  | ok u =>
    cases u
    cases r1 with
    | Err e' => exact absurd hr1 (by simp [ResIs])
    | Ok u =>
      unfold MIs at hm1
      simp only at hq
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (Rel.MapIs.get Rel.run_cmp hm1.waiting r) fun o ho => ?_
      cases hw : q1.waiting (Rel.num r) with
      | none =>
        rw [hw] at ho hq
        cases ho
        have := Result.ok_injective hq; subst this
        simp only [bind_tc_ok]
        refine spec_bind (refruns_spec_and (Rel.MapIs.remove Rel.num_inj Rel.run_cmp hm1.waiting r)
          (refcalls_remove_len p1.waiting hm1.waiting.rises r)) fun z hz => ?_
        obtain ⟨o1, bm⟩ := z
        obtain ⟨⟨ho1, hbm⟩, -⟩ := hz
        dsimp only at ho1 hbm
        rw [hw] at ho1
        cases ho1
        simp only [Std.uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
          spec_ok]
        rw [Function.update_eq_self_iff.2 hw.symm] at hbm
        exact ⟨rfl, { hm1 with waiting := hbm }⟩
      | some x =>
        obtain ⟨owner, flight, qc⟩ := x
        rw [hw] at ho hq
        cases ho with
        | some hv =>
        rename_i v
        obtain ⟨vo, vf, vc⟩ := v
        obtain ⟨hvo, hvf, d, hd, hdu, hdt, hds⟩ := hv
        simp only at hvo hvf
        subst hvo hvf
        simp only at hq
        simp only [Std.uncurry_apply_pair]
        by_cases hne : vf = reply.round
        · have hne' : ¬ (vf.val ≠ reply.round.val) := by rw [hne]; simp
          rw [if_neg hne'] at hq
          have hlt : vf.val < Usize.max := by
            by_contra hlt; rw [if_pos hlt] at hq; exact absurd hq Aeneas.Std.fail_not_ok
          rw [if_neg (not_not.2 hlt)] at hq
          have hfl : reply.round.val < Usize.max := hne ▸ hlt
          simp only [hne, bne_self_eq_false, Bool.false_eq_true, if_false]
          refine spec_bind (refruns_spec_and (Rel.MapIs.remove Rel.num_inj Rel.run_cmp hm1.waiting r)
            (refcalls_remove_len p1.waiting hm1.waiting.rises r)) fun z hz => ?_
          obtain ⟨o1, bm⟩ := z
          obtain ⟨⟨ho1, hbm⟩, hlenb⟩ := hz
          dsimp only at ho1 hbm hlenb
          rw [hw] at ho1
          cases ho1 with
          | some hv1 =>
          rename_i v1
          obtain ⟨vo1, vf1, vc1⟩ := v1
          obtain ⟨hvo1, hvf1, d1, hd1, hdu1, hdt1, hds1⟩ := hv1
          simp only at hvo1 hvf1
          simp only [Std.uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch]
          have hvf1' : vf1 = reply.round := by
            apply UScalar.eq_of_val_eq; rw [hvf1, hne]
          subst hvf1'
          refine spec_bind (Usize.add_spec (x := reply.round) (y := 1#usize)
            (by have h1 : (1#usize : Usize).val = 1 := rfl; rw [h1]; omega)) fun i hi => ?_
          have hp2 : MIs X { p1 with waiting := bm }
              { q1 with waiting := Function.update q1.waiting (Rel.num r) none } := { hm1 with waiting := hbm }
          have hcl : ChainLike X vc1 qc := ⟨d1, hd1, hdu1, hdt1⟩
          have hnb : bm.items.length ≤ Usize.max := le_trans hlenb (le_trans hlen1 hn)
          have hiv : i.val = reply.round.val + 1 := by rw [hi]; rfl
          rw [← hvo1, hne, ← hiv] at hq
          exact advance_ref X hf hp2 r vo1 hcl (some (some reply)) (by simp) i hnb (by simpa [link.line.got] using hq)
        · have hne' : vf.val ≠ reply.round.val := fun h => hne (UScalar.eq_of_val_eq h)
          rw [if_pos hne'] at hq
          have := Result.ok_injective hq; subst this
          simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, if_true, spec_ok]
          exact ⟨rfl, hm1⟩

set_option maxHeartbeats 2000000 in
theorem show_ref (hf : DutyFun X) {p : Participant} {q : QM} (hp : MIs X p q) (r : participant.Run)
    (hn : p.waiting.items.length ≤ Usize.max)
    {y : Except EndQ Bytes × QM} (hq : q.showEnd (Parts.run X) (Rel.num r) = .ok y) :
    (haveI := X; Participant.disclose p r) ⦃ y' => ResIs (fun v m => bytes v.val = m) y'.1 y.1 ∧ MIs X y'.2 y.2 ⦄ := by
  unfold Participant.disclose
  refine spec_bind (refruns_spec_and (sound_ref X hp) (@sound_len X p)) fun y1 hy1 => ?_
  obtain ⟨r1, p1⟩ := y1
  obtain ⟨⟨hr1, hm1⟩, hlen1⟩ := hy1
  unfold PartyQ.showEnd at hq
  generalize q.sound = qs at hq hr1 hm1
  obtain ⟨e, q1⟩ := qs
  cases e with
  | error ex =>
    have := Result.ok_injective hq; subst this
    cases r1 with
    | Ok u => exact absurd hr1 (by simp [ResIs])
    | Err e' =>
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
        spec_ok]
      exact ⟨hr1, hm1⟩
  | ok u =>
    cases u
    cases r1 with
    | Err e' => exact absurd hr1 (by simp [ResIs])
    | Ok u =>
      unfold MIs at hm1
      simp only at hq
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (refruns_spec_and (Rel.MapIs.remove Rel.num_inj Rel.run_cmp hm1.waiting r)
        (refcalls_remove_len p1.waiting hm1.waiting.rises r)) fun z hz => ?_
      obtain ⟨o1, bm⟩ := z
      obtain ⟨⟨ho1, hbm⟩, hlenb⟩ := hz
      dsimp only at ho1 hbm hlenb
      simp only [Std.uncurry_apply_pair]
      cases hw : q1.waiting (Rel.num r) with
      | none =>
        rw [hw] at ho1 hq
        cases ho1
        have := Result.ok_injective hq; subst this
        simp only [core.option.Option.ok_or, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from,
          spec_ok]
        rw [Function.update_eq_self_iff.2 hw.symm] at hbm
        exact ⟨rfl, { hm1 with waiting := hbm }⟩
      | some x =>
        obtain ⟨owner, flight, qc⟩ := x
        rw [hw] at ho1 hq
        cases ho1 with
        | some hv =>
        rename_i v
        obtain ⟨vo, vf, vc⟩ := v
        obtain ⟨hvo, hvf, d, hd, hdu, hdt, hds⟩ := hv
        simp only at hvo hvf
        obtain ⟨z, hz, hq2⟩ := okKeeps_bind_eq hq
        simp only [core.option.Option.ok_or, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          Std.uncurry_apply_pair]
        have hp2 : MIs X { p1 with waiting := bm } { q1 with waiting := Function.update q1.waiting (Rel.num r) none } :=
          { hm1 with waiting := hbm }
        have hcl : ChainLike X vc qc := ⟨d, hd, hdu, hdt⟩
        have hnb : bm.items.length ≤ Usize.max := le_trans hlenb (le_trans hlen1 hn)
        rw [← hvo, ← hvf] at hz
        refine spec_bind (advance_ref X hf hp2 r vo hcl (some none) (by simp) vf hnb (by simpa [link.line.got] using hz))
          fun w hw2 => ?_
        obtain ⟨sw, pw⟩ := w
        obtain ⟨hsw, hpw⟩ := hw2
        obtain ⟨zs, zq⟩ := z
        dsimp only at hsw hpw hq2
        cases sw with
        | Err e =>
          cases zs with
          | ok s => exact absurd hsw (by simp [ResIs])
          | error e' =>
            have := Result.ok_injective hq2; subst this
            simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, spec_ok]
            exact ⟨hsw, hpw⟩
        | Ok st =>
          cases zs with
          | error e' => exact absurd hsw (by simp [ResIs])
          | ok s =>
            cases st <;> cases s <;> simp only [ResIs, StepIs] at hsw <;>
              first
              | (simp only at hq2; exact absurd hq2 Aeneas.Std.fail_not_ok)
              | (have := Result.ok_injective hq2; subst this
                 simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
                 exact ⟨hsw, hpw⟩)

end RefRuns
end Refine.MoulinMajorityFull
