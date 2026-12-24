import Flurry.Proof.PathsBase
import Flurry.Statement.Vectors
import ShortLived.Commit
import Common.OracleGames.Proof.Count
import Common.Prog
import Common.Oracle
import Common.Laws
import Common.OracleGames.Proof.Relabel
/-! # The box of hidden openings and the oracles of Low on one family of fixed oracles

A player of the box with side oracles, and a program on the oracles of Low, both run on the points of the box beside the side
oracles. So a bound at each fixed oracle of that family gives a bound on the probabilities. -/
noncomputable section
namespace Flurry.Paths
open Classical Finset Function
open Common hiding map_bind bind_assoc
open scoped ENNReal
variable {Q Z Z' σ α β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- The host h below a program that also calls side oracles. -/
def beside (h : (x : Q) → σ → Prog Z V (R x × σ)) :
    (c : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' c × σ)
  | .inl x, s => (h x s).via fun z => call (Sum.inl z)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
theorem keeps_via (ν : (z : Z') → PMF (V' z)) (p : Prog Z V α) (T : (z : Z') → Option (V' z)) :
    (p.via (R' := Two V V') fun z => call (Sum.inl z)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem serve_keeps (ν : (z : Z') → PMF (V' z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog (Q ⊕ Z') (Two R V') α)
    (T : (z : Z') → Option (V' z)) (s : σ) : ((p.serve (keeps ν) T).serve h s).bind (fun r => .ret (r.1.1, r.2)) =
      ((p.serve (beside h) s).serve (keeps ν) T).bind fun r => .ret r.1 := by
  induction p generalizing T s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b T s)
  | ask c k ih =>
    rcases c with x | z
    · show ((h x s).bind fun r => ((k r.1).serve (keeps ν) T).serve h r.2).bind _ =
        ((((h x s).via _).bind fun r => (k r.1).serve (beside h) r.2).serve (keeps ν) T).bind _
      rw [Law.serve_bind, keeps_via, Law.map_bind, Law.bind_assoc, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1 T r.2)
    · show (((keeps (V := R) ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2).serve h s).bind _ =
        ((keeps (V := V) ν (.inr z) T).bind fun r => ((k r.1).serve (beside h) s).serve (keeps ν) r.2).bind _
      simp only [keeps]
      split
      · exact ih _ T s
      · exact congrArg (Prog.draw _) (funext fun v => ih v _ s)
/-- A host below aside may stand beside the side oracles. -/
theorem serve_aside (ν : (z : Z') → PMF (V' z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog (Q ⊕ Z') (Two R V') α)
    (s : σ) : (aside ν p).serve h s = aside ν (p.serve (beside h) s) := by
  refine Eq.trans ?_ (serve_keeps ν h p (fun _ => none) s)
  exact Law.serve_bind ..
theorem aside_map (ν : (z : Z') → PMF (V' z)) (f : α → β) (p : Prog (Z ⊕ Z') (Two V V') α) :
    f <$> aside ν p = aside ν (f <$> p) := by
  show ((p.serve _ _).bind _).bind _ = ((p.bind _).serve _ _).bind _
  rw [Law.serve_bind, Law.bind_assoc, Law.bind_assoc]; rfl
theorem fixed_renamed (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (g : (z : Z') → V' z) (p : Prog Z V α) :
    fixed g (renamed e m p) = fixed (fun z => m z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _

end Flurry.Paths
