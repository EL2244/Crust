import Refine.MoulinMajorityFull.Proof.CallsRuns
import Refine.MoulinMajorityFull.Proof.PartyRefCall
open Rust
open MoulinMajority moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signing
/-! # The translated start and join give their answers, with the reason of each refusal -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code
open Refine.MoulinMajorityFull.Ref
variable [X : Rust.Ext] {p : Signer} {q : State}

omit X in
theorem digOf_vb (a : Std.Array U8 64#usize) : digOf (bytes a.val) = fixed 64 a.val := rfl

theorem unapproved_spec (h : RefRuns.SIs X p q) (t : task.Task) (new : Bool) :
    Signer.unapproved p t new ⦃ b => b = decide ((ApprovalsQ.pairOf (asked t)).isSome ∧ q.party.approvals.runs (asked t) new = 0) ⦄ := by
  have hs : Rel.SignerIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Signer.unapproved ApprovalsQ.runs ApprovalsQ.pairOf
  split
  · next e => exact (spec_ok _).2 (by simp [asked, e])
  · next r e =>
    split
    · next e' => exact (spec_ok _).2 (by simp [asked, e, e'])
    · next n e' =>
      unfold Participant.resharings_left
      refine spec_bind (approvals_left_spec hs.party.approvals _ _) fun a ha => ?_
      simp only [Std.lift, bind_tc_ok]
      have ec := UScalar.cast_fromBool_val_eq .Usize new
      obtain ⟨a0, a1, ea⟩ := List.length_eq_two.1 a.property
      rw [ea] at ha
      simp only [_root_.Rust.nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
      refine spec_bind (Array.index_usize_spec a _ (by rw [ec]; cases new <;> simp)) fun i hi => (spec_ok _).2 ?_
      simp only [asked, e, e', Option.map_some, digOf_vb, Option.isSome_some, true_and]
      refine decide_eq_decide.2 ?_
      have hz : i = 0#u64 ↔ i.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
      rw [hz, hi]
      cases new <;> simp [ea, ec, ha.1, ha.2, runsAt]

/-- On a start that the test of the task refused, the error names the reason, and nothing changes. -/
theorem started_refused (h : RefRuns.SIs X p q) (t : signer.values.Task) (new : Bool) :
    Signer.started p t new (.Err (.Failed .TaskForm)) ⦃ y =>
      y = (.Err (.TaskRefused (refusal q (bytes t.val) new)), p) ⦄ := by
  have hs : Rel.SignerIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Signer.started refusal
  show (task.Task.read (alloc.vec.Vec.deref t) >>= _) ⦃ _ ⦄
  refine spec_bind (task_read_spec _) fun o ho => ?_
  rw [vec_deref_val] at ho
  rw [← ho]
  simp only [bind_tc_ok, error.Error.Insts.CoreConvertFromEnd.from]
  cases o with
  | none =>
    simp only [bind_tc_ok]
    exact (spec_ok _).2 rfl
  | some t2 =>
    simp only [bind_tc_ok, kind_eq, Option.map_some]
    show (if decide (kindNo t2.kind = kindNo task.Kind.KeyGeneration) = true then
      (_ : Result (core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error × Signer)) else
      (_ : Result (core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error × Signer))) ⦃ _ ⦄
    have e1 : List.ofFn q.committeeHash = bytes p.committee.val := by rw [← hs.committee]; exact ofFn_fixed _ _ (by simp)
    have e2 : p.key_generations = 0#u64 ↔ q.keyGens = 0 := by
      rw [← hs.keyGens]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
    have hl : Participant.lacks p.participant t2.committee = ok (q.party.host.lacks (digOf (asked t2).committee)) := by
      simp only [Participant.lacks, host.Host.lacks]; rw [hs.party.host]; rfl
    have hk : kindNo t2.kind = kindNo task.Kind.KeyGeneration ↔ (asked t2).kind = 1 := Iff.rfl
    have hr : (asked t2).committee = bytes t2.committee.val := rfl
    rw [Values.bytes_ne, hl, e1, ← hr]
    simp only [bind_tc_ok, hk, e2, decide_eq_true_eq]
    have un := fun b => spec_imp_exists (unapproved_spec h t2 b)
    obtain ⟨u0, eu0, rfl⟩ := un false
    obtain ⟨u1, eu1, rfl⟩ := un true
    rw [eu0, eu1]
    simp only [bind_tc_ok, decide_eq_true_eq]
    generalize q.party.host.lacks (digOf (asked t2).committee) = L
    generalize (asked t2).committee = r
    by_cases hA : (asked t2).kind = 1 <;> by_cases hB : r = bytes p.committee.val <;> by_cases hC : q.keyGens = 0 <;>
      cases new <;> cases L <;>
      simp only [hA, hB, hC, ne_eq, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and, and_self,
        if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;>
      first | exact (spec_ok _).2 rfl | (split <;> exact (spec_ok _).2 rfl)

/-- On any other start, the result is the handle and the first message, or the error of the run's end. -/
theorem started_else (h : RefRuns.SIs X p q) (t : signer.values.Task) (new : Bool)
    {r : core.result.Result (participant.Run × alloc.vec.Vec U8) End} (hn : r ≠ .Err (.Failed .TaskForm)) :
    OkKeeps (fun y => match r with
      | .Ok (n, m) => y.1 = .Ok ((p.number, n), m)
      | .Err e => ∃ v, y.1 = .Err v ∧ errorOf (Parts.endQ e) = some v) (Signer.started p t new r) := by
  unfold Signer.started
  refine okKeeps_bind fun o => okKeeps_bind' (Q := fun b => b = false) ?_ fun rf hrf => okKeeps_bind fun z => ?_
  · cases r with
    | Ok v => exact okKeeps_pure rfl
    | Err e =>
      rcases e with t | _ | _ | _ | _ | _ | _
      · cases t <;> first | exact (hn rfl).elim | (simp only [error.Error.Insts.CoreConvertFromEnd.from, bind_tc_ok]; exact okKeeps_pure rfl)
      all_goals (simp only [error.Error.Insts.CoreConvertFromEnd.from, bind_tc_ok]; exact okKeeps_pure rfl)
  · subst hrf
    obtain ⟨read1, keygen⟩ := z
    refine okKeeps_bind' (Q := fun s => s.number = p.number) ?_ fun s hs => ?_
    · cases keygen
      · exact okKeeps_pure rfl
      · exact okKeeps_bind fun _ => okKeeps_pure rfl
    · cases r with
      | Ok v => obtain ⟨n, m⟩ := v; exact okKeeps_pure (by rw [← hs])
      | Err e =>
        obtain ⟨v, hv, he⟩ := from_end e
        simp only [core.convert.IntoFrom.into, hv, bind_tc_ok]
        exact okKeeps_pure ⟨v, rfl, he⟩

theorem start_answers (hw : System.Platform.numBits = 64) (hst : Stands X p q) (t : signer.values.Task) (new : Bool) (y)
    (hq : start X.toTables (Parts.run X) ⟨Parts.carried X⟩ q (bytes t.val) new = .ok y) :
    (if new then Signer.join p t else Signer.start p t) ⦃ r => Answered X begun r y ⦄ := by
  have hs := hst.holds
  have hm0 : RefRuns.MIs X p.participant q.party := hs.party
  unfold start at hq
  cases new <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    (first | unfold Signer.start | unfold Signer.join) <;>
    refine spec_bind (spec_and (RefRuns.sound_ref X hm0) (sound_same p.participant)) fun y1 hy1 => ?_ <;>
    obtain ⟨r1, p1⟩ := y1 <;> obtain ⟨⟨hr1, hm1⟩, hsame⟩ := hy1 <;>
    generalize hqs : q.party.sound = qs at hq hr1 hm1 <;> obtain ⟨e1, q1⟩ := qs <;> dsimp only at hr1 hm1
  all_goals
    cases r1 with
    | Err e =>
      cases e1 with
      | ok u => simp [RefRuns.ResIs] at hr1
      | error e' =>
        obtain rfl : Parts.endQ e = e' := hr1
        obtain rfl := Result.ok_injective hq
        show (core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result Unit End) >>= _) ⦃ _ ⦄
        simp only [Check.branch_err, bind_tc_ok]
        exact spec_bind (residual_end e) fun r ⟨e2, hr2, he2⟩ => (spec_ok _).2
          ⟨by rw [hr2]; exact congrArg _ he2, show Rel.SignerIs _ _ _ _ _ from { hs with party := hm1 }⟩
    | Ok u =>
      cases e1 with
      | error e' => simp [RefRuns.ResIs] at hr1
      | ok u' =>
        cases u'
        have hp1 : p1 = p.participant := hsame ⟨u, rfl⟩
        subst hp1
        show (core.result.Result.Insts.CoreOpsTry.branch (.Ok () : core.result.Result Unit End) >>= _) ⦃ _ ⦄
        simp only [Check.branch_ok, bind_tc_ok]
        have hq1 : q1 = q.party := by
          unfold PartyQ.sound at hqs; split at hqs
          · exact (Prod.mk.inj hqs).2.symm
          · cases (Prod.mk.inj hqs).1
        subst hq1
        obtain ⟨a, ha, hpa⟩ := okKeeps_bind_eq hq
        obtain rfl := Result.ok_injective hpa
        have ha' := ha
        rw [← vec_deref_val t] at ha'
        first | unfold Participant.start | unfold Participant.join
        refine spec_bind (open_ref hm1 hst.key hst.disk hst.committee hst.waiting.le _
          (fun tt ht => ⟨RefCall.carriedOk_of hw X ht, RefCall.carriedOkPacked_of hw X ht⟩) _ ha') fun y2 hy2 => ?_
        obtain ⟨st, m1⟩ := y2
        obtain ⟨hopen, hm2⟩ := hy2
        have hs2 : RefRuns.SIs X { p with participant := m1 } { q with party := a.2 } := { hs with party := hm2 }
        show (Signer.started { p with participant := m1 } t _ st) ⦃ _ ⦄
        obtain ⟨x, mq⟩ := a
        dsimp only at hopen hs2 ⊢
        by_cases ht1 : x = .error (.failed 1)
        · subst ht1
          cases st with
          | Ok _ => simp [OpenIs, RefRuns.ResIs] at hopen
          | Err e =>
            obtain rfl : e = .Failed .TaskForm := endQ_t1 hopen
            refine spec_mono (started_refused hs2 t _) fun y hy => ?_
            subst hy
            exact ⟨by simp, hs2⟩
        · obtain ⟨y, ey, -, hy⟩ := spec_imp_exists (started_ok hs2 t _ hopen ht1)
          have hn : st ≠ .Err (.Failed .TaskForm) := by
            rintro rfl
            cases x with
            | ok _ => simp [OpenIs, RefRuns.ResIs] at hopen
            | error e => exact ht1 (congrArg _ (Eq.symm hopen))
          have h1 := started_else hs2 t _ hn y ey
          refine exists_imp_spec ⟨y, ey, ?_, hy⟩
          cases st with
          | Ok v =>
            obtain ⟨n, m⟩ := v
            cases x with
            | error _ => simp [OpenIs, RefRuns.ResIs] at hopen
            | ok z =>
              obtain ⟨n', m'⟩ := z
              obtain ⟨e1, e2⟩ := hopen
              dsimp only at h1 e1 e2
              rw [h1]
              simp only [begun, handle, e1, e2, hs.number]
          | Err e =>
            cases x with
            | ok _ => simp [OpenIs, RefRuns.ResIs] at hopen
            | error e' =>
              obtain rfl : Parts.endQ e = e' := hopen
              obtain ⟨v, h1, h2⟩ := h1
              rw [h1]
              dsimp only
              rw [if_neg fun c => ht1 (by rw [c]), h2]
end Refine.MoulinMajorityFull.Calls
