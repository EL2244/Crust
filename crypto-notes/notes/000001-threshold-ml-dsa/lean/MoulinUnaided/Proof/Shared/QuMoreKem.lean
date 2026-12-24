import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Whole.Coins.DrawnTop
import MoulinUnaided.Whole.Kit
noncomputable section
namespace MoulinUnaided.Whole.Setting
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Common.Gains (quantum)
open Common (Gains)
open Shared.Gauss (joint Tabled)
open Moulin.Proof.Chain (toKey toSis)
open MoulinUnaided.Whole.Draws (hidden_eq joined_le joined)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {n d h M : ℕ}

attribute [local irreducible] Layer.run Game.chance
theorem middle_mixed : middle ((joint n d h).under (max · 1) 0) M k = middle (mixed n d h (Draws.joined n d h)) M k := by
  have m (j : ℕ) : max (j + 1) 1 = j + 1 := max_eq_left (Nat.le_add_left 1 j)
  simp only [middle, front, Gains.under, joint, quantum, id, m, mul_zero, add_zero]
  congr 1
  funext j i μ
  simp only [Draws.joined, joint, m]
end MoulinUnaided.Whole.Setting
