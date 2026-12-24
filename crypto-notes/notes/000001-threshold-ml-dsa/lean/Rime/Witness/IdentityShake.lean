import Rime.Proof.Identity.Game.ShakeSpec
noncomputable section
namespace Rime.Shake.Identity
open Shared.Games Shared.GamesRime Common
abbrev lax (L : ℕ) : Coded L Unit Unit := ⟨fun _ => pure (), fun _ _ _ _ => pure (some ()), fun _ _ _ _ => pure true⟩
def Winnable : Prop := ∀ L, hedged (lax L) (fun _ => pure (format [] [], ())) = 1
theorem winnable : Winnable := fun L => by
  unfold hedged Common.SigScheme.euf Common.Env.Pr Common.Env.law
  have e : ∀ T, (lawWith (Common.Env.random (lawU L)).answer (.draw (unif Key) fun _ => .ret (true = true ∧ format [] [] ∉ ([] : List Bytes))) T).map
      Prod.fst = .pure True := fun T => by
    simp only [lawWith, PMF.bind_const, PMF.pure_map]; simp
  refine (congrArg (fun p : PMF Prop => (p True).toReal) (Eq.trans (PMF.pure_bind _ _) (b := _) (c := PMF.pure True) ?_)).trans ?_
  · exact e _
  · simp
end Rime.Shake.Identity
