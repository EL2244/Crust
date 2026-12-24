import RimeCapped.Levers.Earned.Witness.Claims
/-! # Respond on one written state -/
noncomputable section
namespace RimeCapped.Levers.Earned.Wit
open Classical Finset Function Common Levers.Row RimeEarned

theorem answers : Answers := by
  intro ρ pr D i a x s f ready j v hv hs cr hc p
  have o : p.Owns 0 () := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : p.Short pr () [j] := by simpa [Purse.Short, p] using h
    simp only [party, o, not_true, if_false, this, if_true]
  · have n : ¬ p.Short pr () [j] := by simpa [Purse.Short, p] using h
    have k : p.Room pr 0 [j] ∧ ∀ j' ∈ [j], (ready j').isSome := ⟨⟨by simp, by simp, by simpa [p] using hc, by simp [p]⟩, by simp [hv]⟩
    refine ⟨{ s with books := s.books.answered (f + j) v.I v.c }, p.pay pr 0 () [j], ?_⟩
    have g : give D x f ready j s = pure (v.y.1 + scale v.c (whole x).1, { s with books := s.books.answered (f + j) v.I v.c }) := by
      simp only [give, hv]; rfl
    simp only [party, o, not_true, if_false, n, State.take, hs, List.getD_cons_zero, test, if_pos k, List.mapM_cons, List.mapM_nil, StateT.run_bind, pure_bind]
    simp only [StateT.run, g, pure_bind]
    simp [hs]
    rfl
end RimeCapped.Levers.Earned.Wit
