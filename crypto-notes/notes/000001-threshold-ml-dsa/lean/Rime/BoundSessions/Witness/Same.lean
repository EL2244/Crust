import Rime.BoundSessions.Witness.Spec
namespace Rime.BoundSessions.Model.Wit
theorem final_eq {ρ : Row} {W : World ρ.n} (k least weak) :
    final (W := W) k least weak = tested k least (if weak then Unbound else Unreleased) := by
  funext f s
  unfold final tested
  refine congrArg _ (funext fun p => congrArg _ (funext fun o => congrArg _ (funext fun g => congrArg _ (funext fun a =>
    congrArg _ (decide_eq_decide.2 ?_)))))
  cases weak <;> exact Iff.rfl
theorem same : WinIsEvent := fun _ _ _ _ _ _ _ _ => by simp only [printed, game, eventChance, final_eq]
end Rime.BoundSessions.Model.Wit
