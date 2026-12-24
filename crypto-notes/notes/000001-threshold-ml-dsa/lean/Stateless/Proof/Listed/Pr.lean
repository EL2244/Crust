import Stateless.Proof.Listed.Plan
import Gyre.Online.Proof.Top
/-! # Chances of the games as means over keys

The chance of each game of the plan, and of each distinguisher, is a mean over the seed and the key (and the sample) of
the recursion `val`. -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section Pr
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger)

/-- The chance of a win with attempts answered by `ans a s` under the seed and matrix `a` and the key `s`. -/
def chance (ans : Rho × Mat → Pair → Answer Empty fun _ => Unit) (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  val H J N (PK.of a (image a.2 s)) (image a.2 s) (Kern.of (ans a s)) (wins H (PK.of a (image a.2 s)))
    (B (a, image a.2 s)) (State.empty, [])

theorem chance_le_one (ans : Rho × Mat → Pair → Answer Empty fun _ => Unit) (a : Rho × Mat) (s : Pair) :
    chance H J N B ans a s ≤ 1 := val_le_one _ _ _ _ _ _ (wins_le_one _ _) _ _

theorem pr_gameWith (ans : Rho × Mat → Pair → Answer Empty fun _ => Unit) :
    (World.plain H expandA).Pr (gameWith H expandA J N B ans) =
      (Gyre.Online.overKeys expandA (chance H J N B ans)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ?_
  exact play_eq H expandA J N B (rho, expandA rho) s _

theorem pr_game : (World.plain H expandA).Pr (game H expandA J N B) =
    (Gyre.Online.overKeys expandA (chance H J N B fun a s => lateAns H J a s 0)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ?_
  refine (play_eq H expandA J N B (rho, expandA rho) s _).trans ?_
  unfold chance
  congr 2

/-- A distinguisher that draws the key and plays, on a sample `g a e` with `e` drawn from `χ`. -/
theorem pr_sampled {β : Type} {ν : PMF β} (g : Rho × Mat → β → Vec 6 Fq)
    (ans : Rho × Mat → Pair → Vec 6 Fq → Answer Empty fun _ => Unit) (D : (World.plain H expandA).Distinguisher (Vec 6 Fq))
    (hD : ∀ a b, D a b = do let s ← sample Stock.key; play H expandA J N B a s (ans a s b)) :
    (World.plain H expandA).Pr (do let a ← (World.plain H expandA).matrix; let e ← sample ν; D a (g a e)) =
      (Gyre.Online.overKeys expandA fun a s => mean ν fun e => chance H J N B (fun a s => ans a s (g a e)) a s).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
  refine (congrArg (mean ν) (funext fun e => ?_)).trans (mean_comm _ _ _)
  refine (congrArg (fun p : Gyre.Online.Closed Prop => mean (law p) ind) (hD (rho, expandA rho) (g (rho, expandA rho) e))).trans ?_
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ?_
  exact play_eq H expandA J N B (rho, expandA rho) s _

/-- The advantage of such a distinguisher, as the difference of two means over keys. -/
theorem mlwe_sampled (χ : PMF Pair) (ans : Rho × Mat → Pair → Vec 6 Fq → Answer Empty fun _ => Unit)
    (D : (World.plain H expandA).Distinguisher (Vec 6 Fq))
    (hD : ∀ a b, D a b = do let s ← sample Stock.key; play H expandA J N B a s (ans a s b)) :
    (World.plain H expandA).mlwe χ D =
      (Gyre.Online.overKeys expandA fun a s => mean χ fun e => chance H J N B (fun a s => ans a s (image a.2 e)) a s).toReal -
      (Gyre.Online.overKeys expandA fun a s => mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => ans a s b) a s).toReal := by
  show (World.plain H expandA).Pr (do let a ← (World.plain H expandA).matrix; let e ← sample χ; D a (image a.2 e)) -
    (World.plain H expandA).Pr (do let a ← (World.plain H expandA).matrix; let e ← sample (unif (Vec 6 Fq)); D a e) = _
  rw [pr_sampled H expandA J N B (fun a e => image a.2 e) ans D hD, pr_sampled H expandA J N B (fun _ b => b) ans D hD]
end Pr
end Stateless.Listed
