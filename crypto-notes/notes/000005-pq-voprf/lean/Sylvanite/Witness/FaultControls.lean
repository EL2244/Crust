import Sylvanite.Witness.Answered
import Sylvanite.Witness.FaultOnce
/-! The claim on faults has content. An open latch passes results on, and the statements on the latch exclude a wrong reply.
One wrong computation and one changed number are faults of the model and are caught. Two equal wrong computations, or one
without the second computation, are released. -/
open Aeneas Aeneas.Std sylvanite_core Result
namespace Sylvanite.Witness.Faults
open Impl Impl.Api Impl.Sum Fault

theorem latch_open {Q R} (fault : R) (h : ℕ → Q → R) (q) (n : h 1 q ≠ fault) :
    view fault h (fun v => if v.length = 0 then .start q else .finish 0) 2 = [none, some (h 1 q)] := by
  simp [view, play, step, n]

theorem latch_closes {Q R} (fault : R) (h : ℕ → Q → R) (q) (n : h 1 q = fault) :
    view fault h (fun v => if v.length = 1 then .finish 0 else .start q) 3 = [none, some fault, some fault] := by
  simp [view, play, step, n]

/-- Under `Price`, a call behind the latch shows a reply other than the faultless one or Fault with probability zero. -/
theorem wrong_never (p : Price) {Q R Ω : Type} [MeasurableSpace Ω] (fault : R) (μ : MeasureTheory.Measure Ω) (h inner : Ω → ℕ → Q → R)
    (H : ∀ ω, RightOrFault fault (h ω) (inner ω)) (q) :
    μ {ω | let v := view fault (inner ω) (fun v => if v.length = 0 then .start q else .finish 0) 2
      v ≠ [none, some (h ω 1 q)] ∧ v ≠ [none, some fault]} = 0 := by
  refine le_zero_iff.1 ((p fault μ h inner _ (fun ω v => v ≠ [none, some (h ω 1 q)] ∧ v ≠ [none, some fault]) 2 H).trans
    (Finset.sum_eq_zero fun k _ => ?_).le)
  convert MeasureTheory.measure_empty (μ := μ)
  refine Set.eq_empty_of_forall_notMem fun ω ⟨a, b⟩ => ?_
  by_cases e : Fault.cut fault (h ω) k 1 q = fault
  · exact b (by simp [view, play, step, e])
  · refine a ?_
    have : Fault.cut fault (h ω) k 1 q = h ω 1 q := by unfold Fault.cut at e ⊢; split <;> simp_all
    simp [view, play, step, e, ← this]

/-- Under `OneNumber` the same holds in every run, and under `Replayed` a server halted at once shows nothing of `h`. -/
theorem halted_runs (o : OneNumber) (r : Replayed) {Q R : Type} (fault : R) (h h' inner : ℕ → Q → R) (H : RightOrFault fault h inner) (q) :
    let A : List (Option R) → Move Q := fun v => if v.length = 0 then .start q else .finish 0
    (view fault inner A 2 = [none, some (h 1 q)] ∨ view fault inner A 2 = [none, some fault]) ∧
    ∀ B n, view fault (Fault.cut fault h 0) B n = view fault (Fault.cut fault h' 0) B n := by
  refine ⟨?_, fun B n => r fault h h' B 0 rfl n n.zero_le⟩
  obtain ⟨k, -, e⟩ := o fault h inner H (fun v => if v.length = 0 then .start q else .finish 0) 2
  rw [e]
  by_cases c : Fault.cut fault h k 1 q = fault
  · exact .inr (by simp [view, play, step, c])
  · have : Fault.cut fault h k 1 q = h 1 q := by unfold Fault.cut at c ⊢; split <;> simp_all
    exact .inl (by simp [view, play, step, c, ← this])

theorem one_wrong (a b : api.Server) (f) : Api.Hit.Single ⟨a, b, f, id⟩ ∧ Api.Hit.Single ⟨a, b, id, f⟩ :=
  ⟨.inr (.inr (.inr rfl)), .inr (.inr (.inl rfl))⟩

/-- A stored number of the server that has changed at the second comparison gives Fault, whatever was computed. -/
theorem flip_faults {O} [Hashing O] {R} (k before after : api.Server) (c s₁) (fault r : R) (e : sum.server k = ok c)
    (w : OneWord k after) : Sum.Hit.reply ⟨before, after, s₁, c, r⟩ sum.server fault = fault :=
  have h := (Claim.fault .V192 (O := O)).2.1.1.1
  h.lasting k c fault _ e (.inr (.inl ⟨h.one _ _ w, rfl⟩))

/-- A response with another length. -/
def other (r : Buf) : Buf := if r.length = 0 then .from [0#u8] (by simp; scalar_tac) else .new _
theorem other_ne (r : Buf) : other r ≠ r := fun e => by
  have := congrArg (·.val.length) e
  unfold other at this
  split at this <;> rename_i h
  · rw [show r.val.length = 0 from h] at this; simp at this
  · exact h (this.symm.trans (by simp))

/-- A server that the code loads in the suite, with double decryption, catches one wrong computation and releases two equal ones. -/
theorem hits (s : SuiteId) : ∃ O, letI := Hashing.oracle O
    ∃ cx srv req info r, params_ctx.Ctx.new s.row.rust = ok cx ∧ IsServer cx srv ∧ srv.check = true ∧
      srv.blind_evaluate req info = good r ∧ other r ≠ r ∧
      faulty srv ⟨srv, srv, other, id⟩ req info = bad .Fault ∧
      faulty srv ⟨srv, srv, other, other⟩ req info = good (other r) ∧
      Once.once other srv req info = good (other r) := by
  obtain ⟨O, cx, srv, req, info, r, e, h, c, er⟩ := Answered.answered s
  let _ := Hashing.oracle O
  obtain ⟨cx', e', T⟩ := (Claim.fault s (O := O)).1.1
  obtain ⟨cx'', e'', same⟩ := Once.once_is_code (𝒪 := O) s
  cases ok_injective (e.symm.trans e')
  cases ok_injective (e.symm.trans e'')
  have hc : srv.cx = cx := by obtain ⟨_, _, _, -, rfl⟩ := h; rfl
  refine ⟨O, _, srv, req, info, r, e, h, c, er, other_ne r, ?_, ?_, Once.once_releases srv h _ _ _ _ (by rw [same srv hc, er])⟩
  · rw [(T.wrong srv other req info r h c er).1, if_neg (other_ne r)]
  · have a := er
    unfold api.Server.blind_evaluate at a
    unfold faulty Leak.Of.sylvanite_core.api.Server.blind_evaluate.calling
    obtain ⟨_, e1, a⟩ := Answered.of_bind a
    simp only [e1, bind_tc_ok]
    split at a; · cases ok_injective a
    rename_i c1
    obtain ⟨_, e2, a⟩ := Answered.of_bind a
    simp only [e2, bind_tc_ok, if_neg c1]
    dsimp only at a
    split at a; · cases ok_injective a
    rename_i c2
    simp only [damaged_eq, bind_tc_ok, h.whole, decide_false, Bool.false_eq_true, if_false, if_neg c2] at a ⊢
    obtain ⟨x, ex, a⟩ := Answered.of_bind a
    cases x with
    | Err _ => simp only [widen_eq, bind_tc_ok] at a; cases ok_injective a
    | Ok x =>
      simp only [c, if_true, sylvanite_ct.hide_ref, bind_tc_ok] at a
      obtain ⟨o, eo, a⟩ := Answered.of_bind a
      simp only [conclude_eq, h.whole, not_false_eq_true, true_and] at a
      split at a; swap; · cases ok_injective a
      cases ok_injective a
      subst_vars
      simp only [ex, eo, bind_ok, bind_tc_ok, c, sylvanite_ct.hide_ref, conclude_eq, h.whole, not_false_eq_true, and_self, if_true]

end Sylvanite.Witness.Faults
