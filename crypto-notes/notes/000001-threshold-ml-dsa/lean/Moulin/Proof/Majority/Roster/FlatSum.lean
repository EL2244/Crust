import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Shared.Games.Base.Mean
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Steps
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} (O : (z : Ora) → z.Ans)

theorem fixed_list (l : List (Party G × StoredShare)) (f : List (StoredShare × Mat) → X Bool) :
    fixed O ((l.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho) : X _) >>= f) = fixed O (f (l.map fun x => (x.2, O (.a x.2.rho)))) := by
  have e : fixed O (l.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho) : X _) = .pure (l.map fun x => (x.2, O (.a x.2.rho))) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, fixed_bind]
      refine (PMF.pure_bind ..).trans ?_
      rw [fixed_bind, ih]
      exact PMF.pure_bind ..
  rw [fixed_bind, e, PMF.pure_bind]
end MoulinUnaided.Whole.Marking
