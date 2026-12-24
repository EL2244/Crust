import Common.Hops.Proof.Eval
import Graupel.LockHides.Proof.Each
import Graupel.Proof.Gauss.Core.ManyLateBase
import Graupel.Proof.Layer.Prim.Law
import Graupel.Proof.TwoRoundTable
import Graupel.Proof.TwoUpFit
namespace Graupel.Proof.Two.Up
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Lock (each_pmf_map each_bind)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.NoiseDraw (bits)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {P : Finset Party} {k : SmudgeStep} {n : ℕ} {v : Party → Fin n → ZQ} {r : Fin n → ℝ}

theorem real_law (G : (Fin n → ℤ) → ℝ≥0∞) : avg (ask S P k v r).real (fun y => G fun i => (y i).2) =
    avg (each _ fun _ => each n fun i => NoiseDraw.noise (k.draw i)) fun d => G (∑ a, S.noisy k (v (S.hon P a)) (d a)) := by
  simp only [SumRequest.real, ask, shownSum, tableSampler, roundedDraw, each_pmf_map, PMF.map_comp, Hyb.avg_map]
  refine (Hops.Core.Late.mean_each_swap ..).trans (congrArg _ (funext fun d => congrArg G (funext fun i => ?_)))
  rw [Finset.sum_apply]; rfl
end Graupel.Proof.Two.Up.Sums
