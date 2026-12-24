import Refine.MoulinMajorityFull.Proof.PartyPackedRefStart
open Common Rust
open moulin_majority_full.participant moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem endQ_t1 {e : End} (h : Parts.endQ e = .failed 1) : e = .Failed .TaskForm := by
  cases e with
  | Failed t => cases t <;> simp_all [Parts.endQ, Parts.testNo]
  | _ => simp_all [Parts.endQ]

def keyedQ (q : RefRuns.QS) (kb : Bool) : RefRuns.QS := if kb then { q with keyGens := q.keyGens - 1 } else q
omit X in
theorem q_started_ok (q : RefRuns.QS) (task : Bytes) (n : ℕ) (m : Bytes) :
    q.started task (.ok (n, m)) = (.started (some (q.number, n)) (emptyNone m),
      keyedQ q ((taskIn task).elim false (fun a => decide (a.kind = 1)))) := by
  unfold SignerQ.started keyedQ
  split
  · next heq => cases heq
  · simp only; split <;> rfl
omit X in
theorem q_started_err (q : RefRuns.QS) (task : Bytes) (e : EndQ) (he : e ≠ .failed 1) :
    q.started task (.error e) = (.started none none, keyedQ q ((taskIn task).elim false (fun a => decide (a.kind = 1)))) := by
  unfold SignerQ.started keyedQ
  split
  · next heq => cases heq; exact absurd rfl he
  · rfl

theorem unapproved_ok {p : Signer} {q : RefRuns.QS} (h : RefRuns.SIs X p q) (t2 : task.Task) (new : Bool) :
    Signer.unapproved p t2 new ⦃ _ => True ⦄ := by
  have hs : Rel.SignerIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Signer.unapproved
  split
  · exact (spec_ok _).2 trivial
  · split
    · exact (spec_ok _).2 trivial
    · unfold Participant.resharings_left
      refine spec_bind (approvals_left_spec hs.party.approvals _ _) fun a ha => ?_
      simp only [Std.lift, bind_tc_ok]
      have hl : a.val.length = 2 := a.property
      refine spec_bind (Array.index_usize_spec a _ ?_) fun _ _ => (spec_ok _).2 trivial
      have ec := UScalar.cast_fromBool_val_eq .Usize new
      rw [ec]; cases new <;> simp

theorem started_t1 {p : Signer} {q : RefRuns.QS} (h : RefRuns.SIs X p q) (t : signer.values.Task)
    (new : Bool) :
    Signer.started p t new (.Err (.Failed .TaskForm)) ⦃ y' =>
      startedShown y'.1 = (q.started (bytes t.val) (.error (.failed 1))).1 ∧
      RefRuns.SIs X y'.2 (q.started (bytes t.val) (.error (.failed 1))).2 ⦄ := by
  have hQ : q.started (bytes t.val) (.error (.failed 1)) = (.started none none, q) := by unfold SignerQ.started; rfl
  rw [hQ]
  unfold Signer.started
  show (task.Task.read (alloc.vec.Vec.deref t) >>= _) ⦃ _ ⦄
  refine spec_bind (task_read_spec _) fun o _ => ?_
  simp only [bind_tc_ok, error.Error.Insts.CoreConvertFromEnd.from]
  cases o with
  | none =>
    simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩
  | some t2 =>
    simp only [bind_tc_ok, kind_eq]
    show (if decide (kindNo t2.kind = kindNo task.Kind.KeyGeneration) = true then
      (_ : Result (core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error × Signer)) else
      (_ : Result (core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error × Signer))) ⦃ _ ⦄
    have hne : ∀ a b : Array U8 64#usize, core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ _ => True ⦄ := by
      intro a b; simp [core.array.equality.PartialEqArray.ne, core.cmp.PartialEq.ne.default, Code.array_eq]
    have hl : ∀ r, Participant.lacks p.participant r ⦃ _ => True ⦄ := by
      intro r; simp [Participant.lacks, host.Host.lacks]
    split
    · refine spec_bind (hne _ _) fun b _ => ?_
      split
      · exact (spec_ok _).2 ⟨rfl, h⟩
      · split
        · exact (spec_ok _).2 ⟨rfl, h⟩
        · split <;> (refine spec_bind (unapproved_ok h _ _) fun b1 _ => ?_; split <;> exact (spec_ok _).2 ⟨rfl, h⟩)
    · split
      · refine spec_bind (unapproved_ok h _ _) fun b _ => ?_
        split <;> exact (spec_ok _).2 ⟨rfl, h⟩
      · refine spec_bind (hl _) fun b _ => ?_
        split
        · exact (spec_ok _).2 ⟨rfl, h⟩
        · refine spec_bind (unapproved_ok h _ _) fun b1 _ => ?_
          split <;> exact (spec_ok _).2 ⟨rfl, h⟩

theorem started_ok {p : Signer} {q : RefRuns.QS} (h : RefRuns.SIs X p q) (t : signer.values.Task)
    (new : Bool) {r : core.result.Result (participant.Run × alloc.vec.Vec U8) End} {x : Except EndQ (ℕ × Bytes)}
    (hx : OpenIs r x) (hn : x ≠ .error (.failed 1)) :
    Signer.started p t new r ⦃ y' => startedShown y'.1 = (q.started (bytes t.val) x).1 ∧
      RefRuns.SIs X y'.2 (q.started (bytes t.val) x).2 ⦄ := by
  have hs : Rel.SignerIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Signer.started
  show (task.Task.read (alloc.vec.Vec.deref t) >>= _) ⦃ _ ⦄
  refine spec_bind (task_read_spec _) fun o ho => ?_
  rw [vec_deref_val] at ho
  have hkey : (taskIn (bytes t.val)).elim false (fun a => decide (a.kind = 1)) =
      o.elim false (fun t2 => decide (kindNo t2.kind = kindNo task.Kind.KeyGeneration)) := by
    rw [← ho]; cases o <;> simp only [Option.map_none, Option.map_some, Option.elim, asked]
    exact decide_eq_decide.2 Iff.rfl
  have hnum : p.number.val = q.number := hs.number
  have hkg : p.key_generations.val = q.keyGens := hs.keyGens
  have hmsg0 : ∀ m : Bytes, msgOf m = emptyNone m := fun _ => rfl
  have hkeyed : ∀ kb : Bool, RefRuns.SIs X (if kb then { p with key_generations := core.num.U64.saturating_sub p.key_generations 1#u64 } else p)
      (keyedQ q kb) := by
    intro kb; cases kb
    · exact h
    · exact { hs with keyGens := by simp only [if_true, keyedQ]; rw [u64_sat, hkg] }
  have hrest : ∀ (kb : Bool) (rr : core.result.Result (participant.Run × alloc.vec.Vec U8) End),
      OpenIs rr x → kb = (taskIn (bytes t.val)).elim false (fun a => decide (a.kind = 1)) →
      (do
        let self1 ← if kb = true then do
            let i ← Std.lift (core.num.U64.saturating_sub p.key_generations 1#u64)
            ok { p with key_generations := i }
          else ok p
        match rr with
        | core.result.Result.Ok p0 =>
          let (run, message) := p0
          ok (core.result.Result.Ok ((self1.number, run), message), self1)
        | core.result.Result.Err «end» => do
          let e ← core.convert.IntoFrom.into error.Error.Insts.CoreConvertFromEnd «end»
          ok (core.result.Result.Err e, self1)) ⦃ y' => startedShown y'.1 = (q.started (bytes t.val) x).1 ∧
          RefRuns.SIs X y'.2 (q.started (bytes t.val) x).2 ⦄ := by
    intro kb rr hrr hkb
    have hself : (if kb = true then (do
            let i ← Std.lift (core.num.U64.saturating_sub p.key_generations 1#u64)
            ok { p with key_generations := i }) else ok p : Result Signer) =
        ok (if kb then { p with key_generations := core.num.U64.saturating_sub p.key_generations 1#u64 } else p) := by
      cases kb <;> simp [Std.lift]
    rw [hself, bind_tc_ok]
    cases rr with
    | Ok v =>
      obtain ⟨run, msg⟩ := v
      cases x with
      | error e => simp [OpenIs, RefRuns.ResIs] at hrr
      | ok nm =>
        obtain ⟨n, m⟩ := nm
        obtain ⟨hrun, hm⟩ := hrr
        rw [q_started_ok, ← hkb]
        show (ok (core.result.Result.Ok (((if kb then { p with key_generations := core.num.U64.saturating_sub p.key_generations 1#u64 } else p).number, run), msg),
          (if kb then { p with key_generations := core.num.U64.saturating_sub p.key_generations 1#u64 } else p)) :
          Result (core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error × Signer)) ⦃ _ ⦄
        refine (spec_ok _).2 ⟨?_, hkeyed kb⟩
        cases kb <;> simp [startedShown, hnum, hrun, hm, hmsg0]
    | Err e =>
      cases x with
      | ok nm => simp [OpenIs, RefRuns.ResIs] at hrr
      | error e' =>
        have he' : e' ≠ .failed 1 := fun c => hn (by rw [c])
        rw [q_started_err _ _ _ he', ← hkb]
        simp only [core.convert.IntoFrom.into]
        refine spec_bind (Pₘ := fun _ => True) ?_ fun e2 _ => (spec_ok _).2 ⟨rfl, hkeyed kb⟩
        cases e with
        | Failed tt => cases tt <;> simp [error.Error.Insts.CoreConvertFromEnd.from]
        | _ => simp [error.Error.Insts.CoreConvertFromEnd.from]
  refine spec_bind (Pₘ := fun b => b = false) ?_ fun rf hrf => ?_
  · cases r with
    | Ok v => simp
    | Err e =>
      cases x with
      | ok _ => simp [OpenIs, RefRuns.ResIs] at hx
      | error e' =>
        have he : e ≠ .Failed .TaskForm := fun c => hn (by
          have : Parts.endQ e = e' := hx
          rw [← this, c]; rfl)
        cases e with
        | Failed tt => cases tt <;> simp_all [error.Error.Insts.CoreConvertFromEnd.from]
        | _ => simp [error.Error.Insts.CoreConvertFromEnd.from]
  · subst hrf
    cases o with
    | none =>
      simp only [bind_tc_ok]
      exact hrest false r hx (by rw [hkey]; rfl)
    | some t2 =>
      simp only [bind_tc_ok, kind_eq]
      exact hrest _ r hx (by rw [hkey]; rfl)

omit X in
theorem residual_from_end {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      error.Error.Insts.CoreConvertFromEnd (.Err e) ⦃ r => ∃ e', r = .Err e' ⦄ := by
  cases e with
  | Failed tt => cases tt <;> simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      error.Error.Insts.CoreConvertFromEnd, error.Error.Insts.CoreConvertFromEnd.from]
  | _ => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      error.Error.Insts.CoreConvertFromEnd, error.Error.Insts.CoreConvertFromEnd.from]

theorem startOn_ref {p : Signer} {q : RefRuns.QS} (h : RefRuns.SIs X p q) (hk : KeyFits q.party)
    (hd : DiskFits q.party) (hr : Words.committeeTakes X.toTables q.party.committee)
    (hw : p.participant.waiting.items.length ≤ Usize.max) (t : signer.values.Task)
    (hc : ∀ tt : task.Task, taskIn (bytes t.val) = some (asked tt) → CarriedOk tt ∧ CarriedOkPacked tt) (new : Bool)
    {y : Shown × RefRuns.QS}
    (hq : q.startOn (Parts.run X) ⟨Parts.carried X⟩ X.toTables (bytes t.val) new = .ok y) :
    (if new then Signer.join p t else Signer.start p t)
      ⦃ y' => startedShown y'.1 = y.1 ∧ RefRuns.SIs X y'.2 y.2 ⦄ := by
  have hs : Rel.SignerIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  have hm0 : RefRuns.MIs X p.participant q.party := hs.party
  unfold SignerQ.startOn at hq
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
        have hy : y = (.started none none, { q with party := q1 }) := (Result.ok_injective hq).symm
        subst hy
        show (core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result Unit End) >>= _) ⦃ _ ⦄
        simp only [Check.branch_err, bind_tc_ok]
        exact spec_bind (residual_from_end e) fun r ⟨e2, hr2⟩ => (spec_ok _).2
          ⟨by rw [hr2]; rfl, show Rel.SignerIs _ _ _ _ _ from { hs with party := hm1 }⟩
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
        have hy : y = ({ q with party := a.2 } : RefRuns.QS).started (bytes t.val) a.1 := (Result.ok_injective hpa).symm
        subst hy
        have ha' := ha
        rw [← vec_deref_val t] at ha'
        have hc' : ∀ tt : task.Task, taskIn (bytes (alloc.vec.Vec.deref t).val) = some (asked tt) → CarriedOk tt ∧ CarriedOkPacked tt := by
          rw [vec_deref_val]; exact hc
        first | unfold Participant.start | unfold Participant.join
        refine spec_bind (open_ref hm1 hk hd hr hw _ hc' _ ha') fun y2 hy2 => ?_
        obtain ⟨st, m1⟩ := y2
        obtain ⟨hopen, hm2⟩ := hy2
        have hs2 : RefRuns.SIs X { p with participant := m1 } { q with party := a.2 } := { hs with party := hm2 }
        show (Signer.started { p with participant := m1 } t _ st) ⦃ _ ⦄
        by_cases ht1 : a.1 = .error (.failed 1)
        · rw [ht1] at hopen ⊢
          cases st with
          | Ok _ => simp [OpenIs, RefRuns.ResIs] at hopen
          | Err e =>
            have he : e = .Failed .TaskForm := endQ_t1 hopen
            subst he
            exact started_t1 hs2 t _
        · exact started_ok hs2 t _ hopen ht1
end Refine.MoulinMajorityFull.Ref
