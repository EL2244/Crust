import Resets.Refused.Witness.Spec
import Resets.Refused.Logs
/-! # The witness and the control -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Resets.Refused.Witness
open Classical Finset Function Common Common.Threshold Resets.Toy
/-- The compiled form is not deaf, though the plain protocol ignores each input. -/
theorem not_deaf : ¬ model.Deaf := fun d => by
  have h := congrFun (congrFun (d.step () 0 (.inl leave)) ()) ⟨(), ⟨[], fun _ => none⟩, fun _ => (), fun _ => none⟩
  simp [voided, leave, Sessions.Desk.take, pure, hold] at h
theorem bad (w : Log (idle.guarded U)) (s : w.Started () 0 leave) : ¬ model.Protects w (strictAt 0) hold := fun p => by
  have := p.2 ⟨(), 0, ∅, 0⟩ (.next .first ⟨(), by
    simp only [strictAt, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    exact ⟨(), mem_singleton_self _, (), rfl, 0, s⟩⟩)
  exact absurd this.1 (Nat.not_lt_zero _)
/-- The left side of the original claim is 0 after one armed command. -/
theorem old_zero : model.adv .closed ∅ (within (model.unapproved 0)) spoil = 0 := by
  simp [spoil, tell, within, Model.unapproved, Model.forged, Model.valid, Model.adv, Env.pr_eq_mean, Model.game, Model.play, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map, Model.static]
  rw [ind_neg, ENNReal.toReal_zero]
  rintro ⟨⟨p, -⟩, -⟩
  refine bad ⟨(), [.step () 0 (.inl leave) .done []]⟩ ⟨_, _, List.mem_singleton_self _⟩ ?_
  simpa [Model.static] using p
theorem good (w : Log (idle.guarded U)) (c : ¬ w.Corrupt ()) (a : ∀ r t, ¬ w.Started () r (.sign t)) :
    model.Protects w.voided (strictAt 0) hold ∧ model.New w.voided w.voided.Approved false 0 ⟨hold, (), ()⟩ := by
  have s := (Common.Threshold.Refused.Proof.swapPlain _ _ _ (idle.guarded U) model).1 w
  refine ⟨((s _ hold).2.2 fun _ _ h => h.1).2 ⟨.inl trivial, ?_⟩, fun h _ t => ?_⟩
  · have : {c ∈ hold.com.parties | ¬ model.Honest w hold c} = ∅ :=
      filter_eq_empty_iff.2 fun _ _ => not_not.2 ⟨⟨(), rfl, trivial⟩, fun ⟨_, _, y⟩ => c y.1⟩
    unfold Model.Fit; rw [this]; exact ⟨Nat.one_pos, le_rfl⟩
  · obtain ⟨r, -, _, -, _, -, k, y⟩ := t
    obtain ⟨t', e, y⟩ := started_shown.1 y
    cases t' <;> simp [shown] at e
    exact a _ _ y
/-- The new left side is 1. -/
theorem new_one : model.adv .closed ∅ (within (model.unapproved 0).voided) spoil = 1 := by
  simp [spoil, tell, within, Goal.voided, Model.unapproved, Model.forged, Model.valid, Model.adv, Env.pr_eq_mean, Model.game, Model.play, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map, Model.static]
  rw [ind_pos, ENNReal.toReal_one]
  refine ⟨?_, fun H i r x y n a => by simp at a⟩
  simpa [Model.static] using good ⟨(), [.step () 0 (.inl leave) .done []]⟩ (by simp [Log.Corrupt]) (by simp [Log.Started, leave])
theorem budget_zero : model.adv .closed ∅ (within (model.unapproved 0).voided) copied = 0 := by
  simp [copied, tell, within, Goal.voided, Model.unapproved, Model.forged, Model.valid, Model.adv, Env.pr_eq_mean, Model.game, Model.play, Env.closed, Env.fixed,
    Prog.serve, Model.answer, Log.Corrupt, Log.Started, Log.add, Sessions.Desk.take, Sessions.Takes,
    Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind, Prog.bind, pure, Functor.map, Model.static]
  rw [ind_neg, ENNReal.toReal_zero]
  rintro ⟨-, b⟩
  have := b head () 0 _ () [] (List.mem_cons_self ..)
  rw [filter_true_of_mem] at this
  · simp at this
  · intro j _ g
    exact absurd (g.2 0 1 0 0 (.inr (.start 0 head)) (.inr (.copy 0 1)) [] [] (by simp) (by simp)) (by decide)

theorem wonHolds : Won := ⟨fun _ _ _ _ _ _ _ => rfl, not_deaf, old_zero, new_one, budget_zero⟩
end Resets.Refused.Witness
