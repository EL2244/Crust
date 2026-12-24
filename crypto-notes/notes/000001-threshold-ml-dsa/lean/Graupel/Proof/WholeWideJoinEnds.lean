import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Graupel.Proof.WeightsSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Up
open Common.Hop (val once)
open Common (Game)
open Graupel.Proof.Sign (Engine Top Caps)
open scoped ENNReal

theorem avg_and (p : PMF Bool) (c : Bool) : avg p (fun b => PMF.pure (b && c) true) = if c then p true else 0 := by
  cases c
  · simp [avg]
  · simp only [Bool.and_true, if_true]; rw [← Hop.bind_true, PMF.bind_pure]
end Graupel.Proof.Whole.Wide.Ground
