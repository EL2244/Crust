import Flurry.Proof.PathsBaseKeep
import Flurry.Statement.Vectors
import ShortLived.Commit
import Flurry.Proof.Base.BaseOra
import Common.OracleGames.Proof.Count
import Common.Prog
import Common.Laws
import Common.Oracle
import Common.MLDSA
/-! # Two lemmas: a program on one family of oracles leaves the side table as it is, and the mass of a decided event -/
noncomputable section
namespace Flurry.Paths
open Classical Finset Function
open Common hiding map_bind bind_assoc
open scoped ENNReal
variable {Q Gm Z Z' α β σ : Type} {R : Q → Type} {RG : Gm → Type} {V : Z → Type} {V' : Z' → Type} {w : ℕ}

theorem keeps_left (ν' : (z : Z') → PMF (V' z)) (p : Prog Z V α) (T : Tab V') :
    (p.via (R' := Two V V') fun z => call (Sum.inl z)).serve (keeps ν') T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem map_decide (p : PMF Prop) : p.map (fun a : Prop => decide a) true = p True := by
  rw [PMF.map_apply, tsum_eq_single True]
  · simp
  · intro a ha
    have : ¬ a := fun h => ha (eq_true h)
    simp [this]
end Flurry.Paths
