import Flurry.Proof.ToPoolOn
import Flurry.Proof.ToPoolCount
import Flurry.Proof.Plan
import Flurry.Proof.PoolAll
import Common.MLDSA
import Common.Basic
import Common.Tools.Mean
import Common.Oracle
import Common.Prog
import Common.Dist
/-! # The step into the pool and out of it -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function ToPool
open scoped ENNReal

theorem ToPool.start (G : Setting) (A : Mat) : OnRel A (.empty : Mem G) (.empty 0, ()) (.empty, 0) := by
  refine ⟨⟨_, rfl⟩, fun _ => ?_, fun _ _ h => absurd h (Option.some_ne_none _).symm, fun _ _ _ => rfl⟩
  show (0 : Vec 6 Fq) = image A (0, 0)
  exact (image_zero A).symm
theorem pools (hK : Keeping) : Pools := by
  intro G E 𝒜 qS qD v few peak hs
  obtain ⟨I, hI⟩ := hK G few peak
  have count := early_calls 𝒜 (won E) v fun rho A => (hs rho A).2.2
  refine ⟨?_, count, ?_⟩
  · rw [Pool.starts]
    refine le_of_le_of_eq (ENNReal.toReal_mono (chance_ne_top _) ?_) (Pr_beside (fun A x s => Pool.drawn (rowOf G) A x s)
      (fun A => play (guard (sim A (pooled A))) A .empty 𝒜 (reading (sim A (pooled A)) A (won E))) 0).symm
    refine (chance_le 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
    rw [one_mul, add_zero, mean_game, mean_hosted]
    refine mean_mono _ fun A _ => ?_
    refine le_of_eq_of_le (mean_pure _ _) (mean_mono _ fun rho _ => ?_)
    rw [worth_still]
    refine (on_parts g A (fun x s => Pool.drawn (rowOf G) A x s) (fun _ _ => by rw [Pool.drawn, PMF.monad_map_eq_map]; congr!)
      fun _ _ => by rw [Pool.drawn, PMF.monad_map_eq_map]; congr!).worth_le hI rho A ?_ _ (.empty 0, ()) (.empty, 0) (start G A)
    rintro f m ok x s ⟨_, t⟩ ⟨⟨op, rfl⟩, -⟩ w
    exact w
  · rw [Pool.ends _ _ (toPool E 𝒜) v count]
    refine le_of_eq_of_le (Pr_beside (fun _ x s => Pool.deferred (rowOf G) x s)
      (fun A => play (guard (sim A (pooled A))) A .empty 𝒜 (reading (sim A (pooled A)) A (won E))) 0)
      (ENNReal.toReal_mono (chance_ne_top _) ?_)
    refine (chance_le 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
    rw [one_mul, add_zero, mean_game, mean_hosted]
    refine mean_mono _ fun A _ => ?_
    rw [show (pure Kept.empty : PMF (Kept G)) = PMF.pure .empty from rfl, mean_pure]
    refine mean_mono _ fun rho _ => ?_
    rw [worth_still]
    refine (off_parts g A (fun x s => Pool.deferred (rowOf G) x s) (fun _ _ => by rw [Pool.deferred, PMF.monad_map_eq_map]; congr!)
      fun _ _ => by rw [Pool.deferred, PMF.monad_map_eq_map]; congr!).worth_le hI rho A ?_ _ (.empty, 0) (.empty, ()) rfl
    rintro f m ok x s ⟨_, t⟩ rfl w
    exact w
end Flurry
