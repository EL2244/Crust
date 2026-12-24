import MoulinUnaided.Proof.Shared.Mark
import MoulinUnaided.Proof.Whole.Channels.LateMarkCountLayer
import MoulinUnaided.Proof.Whole.Channels.MarkCountMove
noncomputable section
namespace MoulinUnaided.Whole.Committees.Mark
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Move Act World)
open MoulinUnaided.Whole.CrsLayer (Cell2 Supply Written)
open Moulin.Engine.Pace
open Moulin.Proof.Mark (plain)
open MoulinUnaided.Whole.Parts.Mark (Face)
open Common (onBelow onSide)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def cap : ℕ := 192 * 16384 + 1
attribute [local irreducible] cap
theorem cap_le : 192 * 16384 + 1 ≤ cap := by unfold cap; exact le_rfl
theorem load_le (y : Move (Face G)) : load cap 128 y ≤ y.heavy.toNat * cap := by
  cases y
  case pass => exact (le_trans (by norm_num) cap_le : 128 ≤ cap).trans (one_mul _).ge
  all_goals first | exact (one_mul _).ge | exact Nat.zero_le _
end MoulinUnaided.Whole.Committees.Mark
