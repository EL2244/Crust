import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Coins.Setting
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Shared.Games Common MoulinUnaided.Box Finset _root_.Real
open Common.Gains (quantum)
open Common (Gains)
open Shared.Gauss (joint Tabled)
open Moulin.Proof.Chain (toKey toSis)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {n d h M : ℕ}
theorem first_le (n : ℕ) : (1 : ℝ) / 2 ^ 100 ≤ (n + 1) * (0.83 / 2 ^ 65) ∧
    2 * ((n + 1 : ℝ) * (0.83 / 2 ^ 65)) ≤ (n + 1) * (0.83 / 2 ^ 64) := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  constructor <;> linarith
theorem tabled_le (t : Tabled n d h) : n + d + h ≤ 2 ^ 258 := by obtain ⟨a, b, c⟩ := t; omega

end MoulinUnaided.Whole.Committees
