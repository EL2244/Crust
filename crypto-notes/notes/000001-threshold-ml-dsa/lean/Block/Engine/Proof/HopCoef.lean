import Block.Engine.Proof.BaseEach
import Moulin.Proof.Engine.HopCoef
open Common Common.Coin Common.Subgaussian Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.mean_map)
export Moulin.Engine (Hop.bell Hop.even Hop.law_elt Hop.law_even Hop.law_family Relation.merged lawOf_map)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {Q' : Type} {R : Q' → Type} {d N M : ℕ}

def modOf : Field G → ℕ | .line l => l.mod | .ka _ | .kb _ => QK | _ => Q
def flatLaw : PMF (Field G → O) := (Subgaussian.pi fun f : Field oneSeat => even f.stride (modOf f)).map fun u f => u f.merged

theorem law_flat (a : (x : Q') → PMF (R x)) : lawOf a (flat : Coin.Prog Q' R (Field G → O)) = flatLaw := by
  unfold flat; rw [lawOf_map, law_family]; unfold flatLaw
  congr 2; funext f; rw [law_even]; cases f <;> rfl
theorem law_hard (d : ℕ) : lawOf (portLaw true) (hard (G := G) d) = bell d := by
  unfold hard draw; rw [law_elt, lawOf_call]; rfl
end MoulinBlock.Engine.Hop
