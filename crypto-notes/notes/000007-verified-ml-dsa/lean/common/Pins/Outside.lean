import Lang.Base
/-! The view hides the private part of a reply and nothing else. -/
namespace MlDsa.Pins
theorem outside_eq {e e' : Ev} : outside e = outside e' ↔ e = e' ∨ ∃ a b b', e = .reply a b ∧ e' = .reply a b' := by
  refine ⟨fun h => ?_, ?_⟩
  · cases e <;> cases e' <;> simp only [outside, reduceCtorEq, Ev.leak.injEq, Ev.hash.injEq, Ev.reveal.injEq, Ev.reply.injEq] at h
    case reply.reply => cases h.1; exact .inr ⟨_, _, _, rfl, rfl⟩
    all_goals simp [h]
  · rintro (rfl | ⟨_, _, _, rfl, rfl⟩) <;> rfl
end MlDsa.Pins
