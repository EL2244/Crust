import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset Shared.Games Common MoulinUnaided.Box
open Common (Layer Game Gains Nothing Sends)
open Moulin.Proof.Box (X)

theorem le_of_near {c r x e : ℝ} (h : Near c r x e) : c ≤ (√(r + e) + x) ^ 2 :=
  (Real.sqrt_le_left ((Real.sqrt_nonneg c).trans h)).1 h
end MoulinUnaided.Whole.Committees
