import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.SpecPlant
import Moulin.Proof.Chain.TopNum
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
noncomputable section
namespace Moulin.Proof.Part
open Classical Shared.Games Common Moulin.Proof.Chain
open Common.Hop (calls_le chance_nonneg)
open Moulin.Proof.Chain.Wide (Forwards)
open MoulinUnaided.Box (Setup)

theorem bound_nonneg (C v M D) : 0 ≤ Wide.boundOn C law21 4096 v M D := Finset.sum_nonneg fun _ _ =>
  add_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (psibar_nonneg _) _) (Real.rpow_nonneg (core_nonneg ..) _))
end Moulin.Proof.Part
