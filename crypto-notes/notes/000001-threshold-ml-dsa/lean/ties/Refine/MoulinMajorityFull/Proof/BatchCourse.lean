import Refine.MoulinMajorityFull.Proof.BatchCourseMid
import Refine.MoulinMajorityFull.Proof.BatchEarly
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateLaws
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.Online _root_.Rust MoulinMajority
open moulin_majority_full.coordinator moulin_majority_full.key_share moulin_majority_full.params moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full

variable (X : MoulinMajority.Rust.Ext)

theorem carry_meets {G : Setup} (c : alloc.sync.Arc quorum.Quorum) (t : MoulinMajority.Task G) (start : Array (Array U8 64#usize) 2#usize)
    (task : task.Task) (roster : Committee) (key : fips.PublicKey) (fresh : Array (Array U8 64#usize) 2#usize)
    (D : RunState G) (tape : List Inbound) (f : plan.Finding) (hf : toldOf f = {}) (hc : QuorumFits c.val t) (ht : D.l.task = t) (k0 : t.slots = 0)
    (hj : CoordinatorJob X.toTables start (.Batch task roster key fresh) (.batch D)) :
    Meets X.toTables (runStateLine t) Failed
      (batch.carry_on (Relay.mk { past := tape } c start.val[0]! start.val[1]! false false f) task roster key fresh)
      (batchRun.run D) (taped ((cargosOf t tape).map Cargo.got))
      fun y d v => match v.1 with
        | .done p => ∃ o, y = .Ok o ∧ DoneIs (coordinatorRels X.toTables) o (.ready v.2 p) ∧ v.2.l.task = t.afterCommit ∧ leftOf d = {}
        | .last _ => False := by
  obtain ⟨S, K, i, hD, hi, hkind, hK, hseats, hlaid, hpk, hnu, hdr, h32⟩ := hj
  subst ht
  have hDt : D.l.task = Task.batch S D.key K := by rw [hD]; rfl
  have hn0 : D.l.n = 0 := by rw [hD]; rfl
  have hz : D.l.attempts = 0 := by rw [hD]; rfl
  have hst : D.l.start = 0 := by rw [hD]; rfl
  have hsm : D.l.live ≤ 32 ∧ D.l.taken ≤ 32 := by rw [hD]; simp [bareLink]
  have hparts : (MoulinMajorityFull.asked task).parts = D.l.parts := by rw [hD]
  have hnew : D.l.task.receivers = ∅ := by rw [hDt]; rfl
  rw [batchRun_eq, Batch.party_eq _ _ hnew k0]
  unfold batch.carry_on
  rw [← Aeneas.Std.bind_assoc_eq (Committee.params roster) named]
  refine meets_spec_bind (committee_named hlaid h32) fun o ⟨cl, ho, hcl⟩ => ?_
  subst ho
  simp only [core.option.Option.ok_or, bind_tc_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok cl : core.result.Result Params End) =
      ok (core.ops.control_flow.ControlFlow.Continue cl) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
  simp only [bind_tc_ok]
  rw [show (do let _ ← exchange {}
               let (out, seen, n, r) ← Batch.batchShows D.l.task D.l.party
               D.l.task.plan.check D.l.task D.l.party seen n
               let _ ← exchange { echo := D.l.task.parties, step := .commit }
               pure (Batch.keptOf D.l.task out r) : PreCommit G (PrepResult G)) =
      (exchange {}).bind (fun _ => do
                 let (out, seen, n, r) ← Batch.batchShows D.l.task D.l.party
                 D.l.task.plan.check D.l.task D.l.party seen n
                 let _ ← exchange { echo := D.l.task.parties, step := .commit }
                 pure (Batch.keptOf D.l.task out r)) from rfl]
  rw [StateT.run_bind, earlyP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
  simp only [Std.lift, bind_tc_ok]
  have kp : D.kept = false := by rw [hD]
  have e0 : RunStateIn D.l.task (Relay.mk { past := tape } c start.val[0]! start.val[1]! false false f) D :=
    ⟨⟨hc, fun h => absurd hn0 h, fun h => absurd hn0 h, fun h => absurd hn0 h, kp.symm, by simp [hn0, hst, kp], ⟨rfl, hf, rfl, rfl⟩⟩,
      by simp [kp], fun h => by simp [kp] at h⟩
  have hbefore : Before D := ⟨hz, hst, hsm, by rw [← hnu]; simp [bytes], by rw [← hdr]; simp [bytes]⟩
  rw [← hDt] at hkind
  have hti : (UScalar.cast UScalarTy.Usize task.attempts).val = D.l.task.attempts := by
    rw [U8.cast_Usize_val_eq, hK, hDt]; rfl
  have few : task.parties.val.length ≤ 128 := by
    have e := congrArg List.length hseats
    rw [Rust.nats, List.length_map, List.length_map, ← hDt] at e
    rw [e]; exact olds_few hc.ok hc.batch.1
  rw [show taped ((cargosOf D.l.task tape).map Cargo.got) = runStateLine D.l.task (Relay.mk { past := tape } c start.val[0]! start.val[1]! false false f) by
    rw [line_clear e0.clear]; simp [Line.start, cargosOf, taped]]
  refine meets_spec_bind (first_meets e0 hn0 hbefore task hkind hparts few _ hti) fun fs hm => ?_
  refine meets_bind (k := fun r d' => uncurry _ (r, d')) hm ?_ ?_
  · rintro _ d1 ⟨v1, D1⟩ ⟨y, c1, rfl, hy, hD1, hv⟩
    have hD0past : D.past = [] := by rw [hD]
    obtain ⟨hv1, hD1e⟩ := Prod.mk.inj hv
    obtain ⟨r1, l1, rfl⟩ : ∃ r l, v1 = .done (r, l) := ⟨_, _, hv1⟩
    simp only [uncurry_apply_pair, afterLast]
    rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok y : core.result.Result link.received.Received End) =
        ok (core.ops.control_flow.ControlFlow.Continue y) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
    simp only [bind_tc_ok]
    have hK0 : K = (K.attempts : Size) := by
      have := hc.batch.1
      rw [hDt] at k0 this
      obtain ⟨a, b, w⟩ := K
      obtain rfl : b = 0 := k0
      obtain ⟨-, rfl⟩ | ⟨u, -⟩ := this.2.2.2.2.2.2
      exacts [rfl, by omega]
    rw [hkind, show moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq (kindOf D.l.task) .Packed = .ok false by
      rw [hDt, hK0]; simp [moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, moulin_majority_full.task.Kind.read_discriminant, kindOf]]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    have hA : EarlyAt D y 2 d1 D1 := by
      rw [hD1e] at hD1 ⊢
      refine ⟨hD1, before_landed X.toTables hbefore c1, by show D.l.n + 1 + 1 = 2; omega,
        by show (D.past ++ [c1]).length = D.l.n + 1; simp [hD0past, hn0], ?_, fun h => by simp [hn0] at h,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      convert hy using 1
      show (D.past ++ [c1]).getD 0 {} = c1
      simp [hD0past]
    have hcl' : ClassReads cl (G.params D.l.task.committee) := by rw [hDt]; exact hcl
    have hok : D.l.task.Ok := hc.batch.1
    have hK4 : 4 ≤ D.l.task.attempts ∧ D.l.task.attempts ≤ 32 ∧ 4 ∣ D.l.task.attempts := by
      rw [hDt] at hok ⊢; exact ⟨hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1⟩
    have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hc.wide]
    have hfew := olds_few hc.ok hok
    have hsmall : Small D.l.task := by
      have h2 : D.l.task.f ≤ 128 := by
        have hinj : Set.InjOn G.point (G.members D.l.task.committee) := (hc.ok.2 D.l.task.committee).1.injOn
        have hon : (G.members D.l.task.committee).card ≤ 128 := by
          calc (G.members D.l.task.committee).card ≤ (Finset.Icc 1 128).card :=
                Finset.card_le_card_of_injOn G.point (fun j _ => Finset.mem_Icc.2 (hc.ok.1 j)) hinj
            _ = 128 := by simp
        have hne : (G.members D.l.task.committee).Nonempty := hok.2.1.mono hok.1
        rcases (hc.ok.2 D.l.task.committee).2.2 with e | ⟨_, hle, _⟩
        · exact absurd e hne.ne_empty
        · show (G.threshold D.l.task.committee - 1) / 2 ≤ 128; omega
      have hnews : D.l.task.receiverList = [] := by rw [hDt]; exact Finset.sort_empty _
      unfold Small; rw [hmax, hnews, List.append_nil]; omega
    have hold : 1 ≤ D.l.task.partyList.length := by
      rw [Task.partyList, Finset.length_sort]; exact Finset.card_pos.2 hok.2.1
    have htb : D.l.task = Task.batch S D.key D.l.task.attempts := by rw [hDt, hK0]; rfl
    rw [show (do let (out, seen, n, r) ← Batch.batchShows D.l.task D.l.party
                 D.l.task.plan.check D.l.task D.l.party seen n
                 let _ ← exchange { echo := D.l.task.parties, step := .commit }
                 pure (Batch.keptOf D.l.task out r) : PreCommit G (PrepResult G)) =
        (Batch.batchShows D.l.task D.l.party).bind (fun x => match x with
          | (out, seen, n, r) => do
                 D.l.task.plan.check D.l.task D.l.party seen n
                 let _ ← exchange { echo := D.l.task.parties, step := .commit }
                 pure (Batch.keptOf D.l.task out r)) from rfl]
    rw [earlyP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
    have hm2 := Batch.early_meets Relay.Insts.Moulin_majority_fullBatchPreparing (runStateLine D.l.task) role (RunStateAt D.l.task D.l.task) (·.l.sid) (·.l.task)
      false (RunStateRound X.toTables D.l.task) (RunStateOut X.toTables D.l.task) (fun _ _ y => y = []) (runState_running D.l.task D.l.task)
      (runState_early_laws (hb := { fresh := fresh, first := y }) k0 hnu hdr hpk D.l.party cl) hA hA.runState.2.1 hti hcl' htb
      ⟨Nat.mod_eq_zero_of_dvd hK4.2.2, by omega, hK4.2.1⟩ hsmall hold (by rw [hmax]; omega)
      (fun k hk => by cases hk; exact ⟨_, _, _, hpk⟩) (by simp)
    refine meets_bind (k := fun r d' => uncurry _ (r, d')) hm2 ?_ ?_
    · rintro r2 d2 ⟨v2, D2⟩ ⟨hA11, hv⟩
      cases v2 with
      | last _ => exact hv.elim
      | done q =>
        obtain ⟨out, seen, n, r3⟩ := q
        obtain ⟨rfl, hr3, prog, pts, outs, rfl, ⟨m, hp, hcl2, hprod⟩, -, dyv, hdy, hOut⟩ := hv
        have hD2t : D2.l.task = D.l.task := hA11.runState.2.1
        have hseat : D2.l.party = D.l.party := hA11.same.2.2.2.1
        have hDseat : D.l.party = i := by rw [hD]; rfl
        have hDdue : D.due = none := by rw [hD]
        have hiold : D.l.party ∈ D.l.task.parties := by
          rw [hDseat, hDt]; exact (Finset.mem_sort _).1 (List.mem_of_mem_head? hi)
        have hC : Check.Checks D.l.task 11 := by
          have := Check.checks_of hc.ok hok hnew hsmall k0
          rwa [if_neg (by omega)] at this
        simp only [uncurry_apply_pair, afterLast]
        rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (prog, pts, outs) :
            core.result.Result (program.Program × dealt.Points × batch.Outputs) End) =
            ok (core.ops.control_flow.ControlFlow.Continue (prog, pts, outs)) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
        simp only [bind_tc_ok]
        rw [show D.l.party = D2.l.party from hseat.symm]
        have hO' : ∀ k (hk : k < outs.attempts.val.length), ∃ τ shown tr, outs.attempts.val[k] = some (τ, shown, tr) ∧
            ∃ y, out.revealed τ.val = some y ∧ Audit.Tab Audit.IsP shown.val 2816 y ∧
              Audit.Tab Audit.IsQ tr.image.val 1536 (fun j => (D2.images (1536 * τ.val + j)).2) ∧
              Audit.Tab Audit.IsQ tr.z.val 1280 (fun k => dyv (2816 * candidateOf D.l.task r3 τ.val + k)) := fun k hk => by
          obtain ⟨τ, sh, tr, e1, x, ex, a, b, c, -⟩ := hOut.attempts k hk
          exact ⟨τ, sh, tr, e1, x, ex, a, b, c⟩
        have hdy' : D2.dy = dyv := hdy
        have hr3' : D2.drawn = r3 := hr3
        refine meets_weaken (mid_meets X (E := D2) (dz := fun τ k => dyv (2816 * candidateOf D.l.task r3 τ + k)) hC hc.batch k0 (hA11.onRunState hiold) (hA11.same.2.2.2.2.2.trans hDdue)
          (by rw [hD2t, hseat, hDseat, hDt]; exact hi) (by rw [hD2t, hseat]; exact hiold) hp hcl2 hprod seen out r3 hcl'
          (by rw [hA11.same.1]; exact hpk) (hOut.mCoordinator rfl) hO' hOut.rising hOut.cover hOut.past (by omega) hK4.2.1
          (fun τ _ k _ => by show dyv _ = D2.dy _; rw [hdy', hr3', hD2t])) (fun _ _ k => endKind_err k) (fun _ _ _ r => r)
    · intro r d' h hk
      obtain ⟨x, rfl⟩ := endKind_err hk
      exact ⟨.Err x, by simp [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], ⟨x, rfl⟩⟩
  · intro r d' h hk
    obtain ⟨x, rfl⟩ := endKind_err hk
    exact ⟨.Err x, by simp [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], ⟨x, rfl⟩⟩

theorem batch_course' {G : Setup} (c : alloc.sync.Arc quorum.Quorum) (t : MoulinMajority.Task G) (start : Array (Array U8 64#usize) 2#usize)
    (task : task.Task) (roster : Committee) (key : fips.PublicKey) (fresh : Array (Array U8 64#usize) 2#usize)
    (D : RunState G) (tape : List Inbound) (hc : QuorumFits c.val t) (ht : D.l.task = t) (k0 : t.slots = 0)
    (hj : CoordinatorJob X.toTables start (.Batch task roster key fresh) (.batch D)) :
    Meets X.toTables (runStateLine t) Failed
      (do let d ← Relay.new { past := tape } c start.val[0]! start.val[1]!
          batch.carry_on d task roster key fresh)
      (Job.batch D).run (taped ((cargosOf t tape).map Cargo.got))
      fun y d e => ∃ o, y = .Ok o ∧ DoneIs (coordinatorRels X.toTables) o e ∧ (∀ D' p, e = .ready D' p → D'.l.task = t.afterCommit) ∧
        leftOf d = {} := by
  simp only [Relay.new, bind_assoc_eq]
  refine meets_spec_bind Cf.nothing_spec fun f hf => ?_
  simp only [bind_tc_ok]
  have e : (Job.batch D).run = (do let (.done p, D) ← batchRun.run D | halt .fail
                                   pure (Ended.ready D p)) := rfl
  rw [e, show batch.carry_on (Relay.mk { past := tape } c start.val[0]! start.val[1]! false false f) task roster key fresh =
    (batch.carry_on (Relay.mk { past := tape } c start.val[0]! start.val[1]! false false f) task roster key fresh >>=
      fun x => .ok (x.1, x.2)) from (bind_pure _).symm]
  refine meets_bind (carry_meets X c t start task roster key fresh D tape f hf hc ht k0 hj) ?_ fun _ _ h hk => ⟨_, rfl, hk⟩
  rintro y d ⟨v, D'⟩ hR
  cases v with
  | last m => exact hR.elim
  | done p =>
    obtain ⟨o, ho, hd, hD, hl⟩ := hR
    exact meets_pure rfl rfl ⟨o, ho, hd, fun D'' p' e => by cases e; exact hD, hl⟩

end Refine.MoulinMajorityFull.Coordinator
