import Resets.Refused.Witness.Spec
/-! # The guarded game is won within the budget, after a round has run -/
noncomputable section
namespace Resets.Refused.Witness
open Classical Finset Function Common Common.Threshold Resets.Toy

/-- One round on the command t, and then a forgery. -/
def after (t : Command τ) : Adversary (idle.guarded U) (Forgery τ) := fun _ => do
  tell (.inl t); tell (.inr (.start 0 head)); tell (.inr (.offer 0 fun _ => (0, .inl t))); tell (.inr (.go 0))
  pure ⟨hold, (), ()⟩
/-- Under a verifier that accepts all, a forgery after a round of other work wins within the budget, with the round in the
log, and the reduction wins against the plain protocol. After a round on a request for the message, neither wins. -/
def WonWithin : Prop := let M : Model idle.plain := .static fun _ => 0; let ask : Command τ := .sign ⟨hold, {()}, (), ()⟩
  model.adv .closed ∅ (within fun f g => do
    pure ((← model.unapproved 0 f g) ∧ ∃ x, .step () 0 x (.ran head ()) [] ∈ g.log.events)) (after (.other ())) = 1 ∧
  model.adv .closed ∅ (within (model.unapproved 0)) (after (.other ())) = 1 ∧
  M.adv .closed ∅ (M.unapproved 0) (unguard ∅ (after (.other ()))) = 1 ∧
  model.adv .closed ∅ (within (model.unapproved 0)) (after ask) = 0 ∧ M.adv .closed ∅ (M.unapproved 0) (unguard ∅ (after ask)) = 0
theorem wonWithin : WonWithin := by
  have budget (w : Log (idle.guarded U)) (c : ¬ w.Corrupt ()) (h : ∀ p r x u n, .step () r x (.holds p u) n ∈ w.events → p = 0) :
      Budget w := fun H i r x y n a => by
    rw [filter_eq_empty_iff.2 fun j _ => not_not.2 ⟨c, fun p p' _ _ _ _ _ _ a b => (h _ _ _ _ _ a).trans (h _ _ _ _ _ b).symm⟩]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [after, tell, within, unguard, replay, Model.unapproved, Model.forged, Model.valid, Model.adv, Env.pr_eq_mean, Model.game,
    Model.play, Env.closed, Env.fixed, Prog.serve, Model.answer, Model.static, Log.Corrupt, Log.Started, Log.add,
    Sessions.Desk.take, Sessions.Takes, Scheme.link, Sessions.Echo.serve, onOracles, Prog.via, lawWith, call, sample, bind,
    Prog.bind, pure, Functor.map]
  · exact (congrArg _ (ind_pos ⟨⟨safe _ _ ⟨Nat.one_pos, rfl⟩ trivial (by simp [Log.Corrupt]) (by simp [Log.Started]),
      fun h _ ⟨_, _, _, _, _, _, _, y⟩ => by simp [Log.Started] at y⟩, budget _ (by simp [Log.Corrupt]) (by simp +contextual)⟩)).trans rfl
  · exact (congrArg _ (ind_pos ⟨⟨safe _ _ ⟨Nat.one_pos, rfl⟩ trivial (by simp [Log.Corrupt]) (by simp [Log.Started]),
      fun h _ ⟨_, _, _, _, _, _, _, y⟩ => by simp [Log.Started] at y⟩, budget _ (by simp [Log.Corrupt]) (by simp +contextual)⟩)).trans rfl
  · exact (congrArg _ (ind_pos ⟨safe _ _ ⟨Nat.one_pos, rfl⟩ trivial (by simp [Log.Corrupt]) (by simp [Log.Started]),
      fun h _ ⟨_, _, _, _, _, _, _, y⟩ => by simp [Log.Started] at y⟩)).trans rfl
  · exact (congrArg _ (ind_neg fun h => h.1.2 hold .first ⟨⟨hold, {()}, (), ()⟩, ⟨rfl, rfl⟩, (), mem_singleton_self _, (), rfl, 0,
      by simp [Log.Started]⟩)).trans rfl
  · exact (congrArg _ (ind_neg fun h => h.2 hold .first ⟨⟨hold, {()}, (), ()⟩, ⟨rfl, rfl⟩, (), mem_singleton_self _, (), rfl, Nat.pair head 0,
      by simp [Log.Started]⟩)).trans rfl
end Resets.Refused.Witness
