import Common.OracleGames.Statement.Tools
import Common.Oracle
import Common.Prog
/-! # The game Reprogram as a host that holds the set points, on a drawn oracle -/
noncomputable section
namespace Common
open Classical Function
variable {X S Y α : Type} [Fintype Y] [Nonempty Y]

/-- The set points F laid over the table T. -/
def laid (F T : X → Option Y) : X → Option Y := fun x => (F x).or (T x)
theorem law_overlay (new : Bool) (D : Reprogram.Player X S Y α) (F T : X → Option Y) :
    Reprogram.law new D (laid F T) = lazy (fun _ => unif Y) (Prod.fst <$> D.serve (overlay new) F) T := by
  induction D generalizing F T with
  | ret a => rfl
  | draw p k ih =>
    change (p.bind fun b => Reprogram.law new (k b) (laid F T)) =
      p.bind fun b => lazy (fun _ => unif Y) (Prod.fst <$> (k b).serve (overlay new) F) T
    simp only [ih]
  | ask x k ih =>
    cases x with
    | set p =>
      change (p.bind fun z => (unif Y).bind fun y => Reprogram.law new (k z) (if new then update (laid F T) z.1 (some y) else laid F T)) =
        p.bind fun z => (unif Y).bind fun y => lazy (fun _ => unif Y)
          (Prod.fst <$> (k z).serve (overlay new) (if new then update F z.1 (some y) else F)) T
      refine congrArg _ (funext fun z => congrArg _ (funext fun y => ?_))
      rw [← ih]
      congr 1
      cases new with
      | false => rfl
      | true =>
        funext x
        by_cases e : x = z.1
        · subst e; simp [laid]
        · simp [laid, update_of_ne e]
    | ask x =>
      cases hF : F x with
      | some y =>
        have e : (Prog.ask (Reprogram.Call.ask x) k : Reprogram.Player X S Y α).serve (overlay new) F = (k y).serve (overlay new) F := by
          simp only [Prog.serve, overlay, hF, Option.elim]; rfl
        have t : laid F T x = some y := by simp [laid, hF]
        rw [e, ← ih]
        simp only [Reprogram.law, t]
      | none =>
        have e : Prod.fst <$> (Prog.ask (Reprogram.Call.ask x) k : Reprogram.Player X S Y α).serve (overlay new) F =
            .ask x fun y => Prod.fst <$> (k y).serve (overlay new) F := by
          simp only [Prog.serve, overlay, hF, Option.elim]; rfl
        have t : laid F T x = T x := by simp [laid, hF]
        rw [e]
        cases hT : T x with
        | some y => rw [hT] at t; simp only [Reprogram.law, lazy, t, hT, ih]
        | none =>
          rw [hT] at t
          simp only [Reprogram.law, lazy, t, hT]
          refine congrArg _ (funext fun y => ?_)
          rw [← ih]
          congr 1
          funext x'
          by_cases e' : x' = x
          · subst e'; simp [laid, hF]
          · simp [laid, update_of_ne e']
theorem overlaid : Overlaid := fun _ _ _ _ _ _ D new => law_overlay new D (fun _ => none) fun _ => none
end Common
