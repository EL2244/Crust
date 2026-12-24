import Refine.MoulinMajorityFull.Proof.BatchCourseBase
import Refine.MoulinMajorityFull.Proof.PackedRun
import Refine.MoulinMajorityFull.Proof.PackedRunCoordinatorCommit
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.Online Refine.MoulinMajorityFull.PackedRun _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.coordinator moulin_majority_full.key_share moulin_majority_full.params moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable (X : MoulinMajority.Rust.Ext)

theorem pk_carry_meets (laws : ring.HeldLaws X) {G : Setup} (c : alloc.sync.Arc quorum.Quorum) (t : MoulinMajority.Task G) (start : Array (Array U8 64#usize) 2#usize)
    (task : task.Task) (roster : Committee) (key : fips.PublicKey) (fresh : Array (Array U8 64#usize) 2#usize)
    (D : RunState G) (tape : List Inbound) (f : plan.Finding) (hf : toldOf f = {}) (hc : QuorumFits c.val t) (ht : D.l.task = t) (z : t.slots ≠ 0)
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
  have ok' : MoulinMajority.Packed.Ok D.l.task := ⟨hc.ok, hc.batch.1, z⟩
  rw [batchRun_eq, show D.l.task.plan.party D.l.task D.l.party = (exchange {}).bind fun _ => engine D.l.task D.l.party by
    rw [Plan.party]; simp only [if_pos z]; rfl]
  unfold batch.carry_on
  rw [← Aeneas.Std.bind_assoc_eq (Committee.params roster) named]
  refine meets_spec_bind (committee_named hlaid h32) fun o ⟨cl, ho, hcl⟩ => ?_
  subst ho
  simp only [core.option.Option.ok_or, bind_tc_ok]
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok cl : core.result.Result Params End) =
      ok (core.ops.control_flow.ControlFlow.Continue cl) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
  simp only [bind_tc_ok]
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
    rw [hkind, kindOf_packed.2 z, show moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq .Packed .Packed = .ok true by
      simp [moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq]]
    simp only [bind_tc_ok, if_true]
    have hA : EarlyAt D y 2 d1 D1 := by
      rw [hD1e] at hD1 ⊢
      refine ⟨hD1, before_landed X.toTables hbefore c1, by show D.l.n + 1 + 1 = 2; omega,
        by show (D.past ++ [c1]).length = D.l.n + 1; simp [hD0past, hn0], ?_, fun h => by simp [hn0] at h,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      convert hy using 1
      show (D.past ++ [c1]).getD 0 {} = c1
      simp [hD0past]
    have hcl' : ClassReads cl (G.params D.l.task.committee) := by rw [hDt]; exact hcl
    have least : D.l.task.partyList.head? = some D.l.party := by rw [hDt, show D.l.party = i by rw [hD]; rfl]; exact hi
    have hC : Setting.Ok (runStateSetting D { fresh := fresh, first := y } cl key) :=
      ⟨runState_pk_laws ok' laws hnu hdr hcl' _, ok', (Finset.mem_sort _).1 (List.mem_of_mem_head? least), hcl', by simp [runStateSetting],
        ⟨by simp [runStateSetting], fun k hk => by cases hk; exact ⟨_, _, hpk⟩⟩, hc.wide⟩
    rw [engine_split ok', show ∀ (p : PreCommit G (ℕ → Broadcast G)) (g : (ℕ → Broadcast G) → PreCommit G (PrepResult G)), p >>= g = p.bind g from fun _ _ => rfl,
      earlyP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
    refine meets_bind (k := fun r d' => uncurry _ (r, d')) (prepare_meets hC (x := d1) (s := D1) (pkAt_two hA) hti) ?_ ?_
    · rintro _ d2 ⟨_, D2⟩ ⟨outs, γ, rfl, rfl, h18, h3, -, -, hO⟩
      simp only [uncurry_apply_pair, afterLast]
      rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok outs : core.result.Result batch.Outputs End) =
          ok (core.ops.control_flow.ControlFlow.Continue outs) by simp [core.result.Result.Insts.CoreOpsTry.branch]]
      simp only [bind_tc_ok]
      exact meets_weaken (pk_commit_meets X ok' h18 (by rw [hD]) least hpk hcl' h3 hO) (fun _ _ k => endKind_err k) fun _ _ _ r => r
    · intro r d' h hk
      obtain ⟨x, rfl⟩ := endKind_err hk
      exact ⟨.Err x, by simp [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], ⟨x, rfl⟩⟩
  · intro r d' h hk
    obtain ⟨x, rfl⟩ := endKind_err hk
    exact ⟨.Err x, by simp [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], ⟨x, rfl⟩⟩

theorem packed_course (laws : ring.HeldLaws X) {G : Setup} (c : alloc.sync.Arc quorum.Quorum) (t : MoulinMajority.Task G)
    (start : Array (Array U8 64#usize) 2#usize)
    (task : task.Task) (roster : Committee) (key : fips.PublicKey) (fresh : Array (Array U8 64#usize) 2#usize)
    (D : RunState G) (tape : List Inbound) (hc : QuorumFits c.val t) (ht : D.l.task = t) (z : t.slots ≠ 0)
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
  refine meets_bind (pk_carry_meets X laws c t start task roster key fresh D tape f hf hc ht z hj) ?_ fun _ _ h hk => ⟨_, rfl, hk⟩
  rintro y d ⟨v, D'⟩ hR
  cases v with
  | last m => exact hR.elim
  | done p =>
    obtain ⟨o, ho, hd, hD, hl⟩ := hR
    exact meets_pure rfl rfl ⟨o, ho, hd, fun D'' p' e => by cases e; exact hD, hl⟩

end Refine.MoulinMajorityFull.Coordinator
