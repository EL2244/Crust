import Refine.MoulinMajorityFull.Proof.PartyPackedRefAdmit
import Refine.MoulinMajorityFull.Proof.PartyRefRunsCalls
import Refine.MoulinMajorityFull.Proof.PartyRefStartOpen
open Common Refine.MoulinMajorityFull.Words Rust
open moulin_majority_full moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem packed_of {y : Bytes} {t : task.Task} (hti : taskIn y = some (asked t)) (hpk : packedTask y = true) :
    t.kind = .Packed := by
  obtain ⟨hf, he⟩ := theOne_some hti
  rw [← he, packedTask, Asked.decode hf] at hpk
  cases hkd : t.kind <;> simp_all [Asked.parts, asked, kindNo]

theorem admit_refPacked {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) (hd : DiskFits q)
    (hr : committeeTakes X.toTables q.committee) (t : task.Task) (hn : Parts.Norm t) (hc : CarriedOk t) (hcp : CarriedOkPacked t)
    (hs : t.parties.val.length < 2 ^ 20) (new : Bool) {y : Bytes} (hti : taskIn y = some (asked t)) :
    Participant.admit p t new ⦃ o => AdmitIs t o (if packedTask y = true then
      q.admitPacked ⟨Parts.carried X⟩ X.toTables (asked t) new else q.admit ⟨Parts.carried X⟩ X.toTables (asked t) new) ⦄ := by
  by_cases hpk : packedTask y = true
  · rw [if_pos hpk]; exact admit_packed h hk hd t (packed_of hti hpk) hn hcp new
  · rw [if_neg hpk]; exact admit_ref h hk hd hr t hn (not_packed_of hti hpk) hc hs new

theorem open_ref {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) (hd : DiskFits q)
    (hr : committeeTakes X.toTables q.committee) (hw : p.waiting.items.length ≤ Usize.max) (s : Slice U8)
    (hc : ∀ t : task.Task, taskIn (bytes s.val) = some (asked t) → CarriedOk t ∧ CarriedOkPacked t) (new : Bool)
    {y : Except EndQ (ℕ × Bytes) × RefRuns.QM}
    (hq : q.openRun (Parts.run X) ⟨Parts.carried X⟩ X.toTables (bytes s.val) new = .ok y) :
    Participant.«open» p s new ⦃ y' => OpenIs y'.1 y.1 ∧ MTie y'.2 y.2 ⦄ := by
  unfold Participant.«open»
  unfold PartyQ.openRun at hq
  refine spec_bind (spec_and (RefRuns.sound_ref X h) (sound_same p)) fun y1 hy1 => ?_
  obtain ⟨r1, p1⟩ := y1
  obtain ⟨⟨hr1, hm1⟩, hsame⟩ := hy1
  have hs0 := RefRuns.sound_ref X h
  generalize hqs : q.sound = qs at hq hr1 hm1
  obtain ⟨e1, q1⟩ := qs
  dsimp only at hr1 hm1
  cases r1 with
  | Err e =>
    cases e1 with
    | ok u => simp [RefRuns.ResIs] at hr1
    | error e' =>
      simp only [RefRuns.ResIs] at hr1
      have hy : y = (.error e', q1) := (Result.ok_injective hq).symm
      subst hy
      show (core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result Unit End) >>= _) ⦃ _ ⦄
      simp only [Check.branch_err, bind_tc_ok, Check.residual_err, spec_ok]
      exact ⟨hr1, hm1⟩
  | Ok u =>
    cases e1 with
    | error e' => simp [RefRuns.ResIs] at hr1
    | ok u' =>
      cases u'
      have hp1 : p1 = p := hsame ⟨u, rfl⟩
      subst hp1
      show (core.result.Result.Insts.CoreOpsTry.branch (.Ok () : core.result.Result Unit End) >>= _) ⦃ _ ⦄
      simp only [Check.branch_ok, bind_tc_ok]
      have hq1 : q1 = q := by
        unfold PartyQ.sound at hqs; split at hqs
        · exact (Prod.mk.inj hqs).2.symm
        · cases (Prod.mk.inj hqs).1
      subst hq1
      dsimp only at hq
      refine spec_bind (spec_and (spec_self (task_read_spec s)) (task_read_norm s)) fun o ⟨⟨eo, ho⟩, hon⟩ => ?_
      cases o with
      | none =>
        have hti : taskIn (bytes s.val) = none := by simpa using ho.symm
        simp only [hti, Option.bind] at hq
        have hy : y = (.error (.failed 1), q1) := (Result.ok_injective hq).symm
        subst hy
        simp only [bind_tc_ok]
        show (moulin_majority_full.check Test.TaskForm false >>= _) ⦃ _ ⦄
        rw [Check.check_eq_ite Test.TaskForm (b := false) (p := False) (by simp), if_neg not_false, bind_tc_ok]
        simp only [Check.branch_err, bind_tc_ok, Check.residual_err, spec_ok]
        exact ⟨rfl, hm1⟩
      | some t =>
        have hti : taskIn (bytes s.val) = some (asked t) := by simpa using ho.symm
        have hs : t.parties.val.length < 2 ^ 20 := by
          have hf := (theOne_some hti).1
          have := hf.parties.1
          simp only [asked, Rust.nats, List.length_map] at this; omega
        simp only [hti, Option.bind] at hq
        simp only [bind_tc_ok]
        refine spec_bind (admit_refPacked hm1 hk hd hr t (hon t rfl) (hc t hti).1 (hc t hti).2 hs new hti) fun a ha => ?_
        generalize hQA : (if packedTask (bytes s.val) = true then PartyQ.admitPacked { carried := Parts.carried X } X.toTables q1 (asked t) new
          else PartyQ.admit { carried := Parts.carried X } X.toTables q1 (asked t) new) = qa at ha hq
        cases ha with
        | none =>
          rw [Option.map_none] at hq
          have hy : y = (.error (.failed 1), q1) := (Result.ok_injective hq).symm
          subst hy
          simp only [bind_tc_ok]
          show (moulin_majority_full.check Test.TaskForm false >>= _) ⦃ _ ⦄
          rw [Check.check_eq_ite Test.TaskForm (b := false) (p := False) (by simp), if_neg not_false, bind_tc_ok]
          simp only [Check.branch_err, bind_tc_ok, Check.residual_err, spec_ok]
          exact ⟨rfl, hm1⟩
        | @some a qa hrel =>
          obtain ⟨t', place, need, b⟩ := a
          obtain ⟨pl, nq, b'⟩ := qa
          obtain ⟨ht', hpl, hneed, hb⟩ := hrel
          dsimp only at ht' hpl hb
          subst ht' hb
          show ((ok (some (t', place, need, b), b) : Result (Option (task.Task × Usize × Need × Bool) × Bool)) >>= _) ⦃ _ ⦄
          rw [bind_tc_ok]
          show (moulin_majority_full.check Test.TaskForm b >>= _) ⦃ _ ⦄
          cases b with
          | false =>
            simp only [Option.map_some] at hq
            have hy : y = (.error (.failed 1), q1) := (Result.ok_injective hq).symm
            subst hy
            rw [Check.check_eq_ite Test.TaskForm (b := false) (p := False) (by simp), if_neg not_false, bind_tc_ok]
            simp only [Check.branch_err, bind_tc_ok, Check.residual_err, spec_ok]
            exact ⟨rfl, hm1⟩
          | true =>
            rw [Check.check_eq_ite Test.TaskForm (b := true) (p := True) (by simp), if_pos trivial, bind_tc_ok]
            simp only [Check.branch_ok, bind_tc_ok, core.option.Option.ok_or]
            show (p1.spend t' new >>= fun self2 => self2.build t' place need) ⦃ _ ⦄
            refine spec_bind (spend_ref hm1 t' new) fun p2 ⟨hm2, hw2⟩ => ?_
            simp only [Option.map_some] at hq
            obtain ⟨a3, hab, hfa⟩ := okKeeps_bind_eq hq
            have hd : Parts.DutyIs X (dutyOf (B := batch.Ready) (W := signing.Signing) (bytes s.val) pl nq) (dutyOfNeed t' place need) := by
              rw [← hpl]; exact build_duty ⟨s, rfl, eo⟩ place hneed
            unfold Participant.build
            cases need <;> simp only [dutyOfNeed] at hd
            all_goals
              simp only [bind_tc_ok, host.ChainDone.new]
              refine spec_bind (RefRuns.begin_ref X dutyFun hm2 none hd (hw2 ▸ hw) hab) fun y3 hy3 => ?_
              obtain ⟨r3, p3⟩ := y3
              obtain ⟨n3, x3, q3⟩ := a3
              obtain ⟨hr3, hm3⟩ := hy3
              show (core.result.Result.Insts.CoreOpsTry.branch r3 >>= _) ⦃ _ ⦄
              cases r3 with
              | Err e =>
                cases x3 with
                | ok _ => simp [RefRuns.ResIs] at hr3
                | error e' =>
                  have hy : y = (.error e', q3) := (Result.ok_injective hfa).symm
                  subst hy
                  simp only [Check.branch_err, bind_tc_ok, Check.residual_err, spec_ok]
                  exact ⟨hr3, hm3⟩
              | Ok v =>
                obtain ⟨run, st⟩ := v
                cases x3 with
                | error _ => simp [RefRuns.ResIs] at hr3
                | ok sq =>
                  obtain ⟨hn3, hst⟩ := hr3
                  cases sq with
                  | send m =>
                    cases st with
                    | Send v =>
                      have hy : y = (.ok (n3, m), q3) := (Result.ok_injective hfa).symm
                      subst hy
                      simp only [Check.branch_ok, bind_tc_ok, spec_ok]
                      exact ⟨⟨hn3, hst⟩, hm3⟩
                    | _ => simp [RefRuns.StepIs] at hst
                  | _ => exact absurd hfa Aeneas.Std.fail_not_ok

end Refine.MoulinMajorityFull.Ref
