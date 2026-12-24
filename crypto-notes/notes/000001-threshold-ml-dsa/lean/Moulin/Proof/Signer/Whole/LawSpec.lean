import Moulin.Engine.Field
import Moulin.Proof.Signer.Whole.Prep
/-! # Slots of a weighted sum and the draw of a block

This module defines `slots`, the transform of the weighted sum of `x y*` on
plain values, and `Drawn`, the bits of one block with the coin and the mask of
each attempt. `MoulinUnaided.Statement.ProgramsGive` states what the programs
give. -/
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games

/-- The transform of the weighted sum of `x y*`, on plain values. -/
def slots (a b : Fp) (x y : Both Fp) : Fin 256 → Fp :=
  a • ∑ j, poly (ntts x.1 * turned (ntts y.1)) j + b • ∑ j, poly (ntts x.2 * turned (ntts y.2)) j
/-- The bits of one block, with the coin and the mask of each of its four attempts. -/
abbrev Drawn := Block × (Fin 4 → Coin × Fp)
instance : Fintype Drawn := inferInstance

end Moulin.Proof.Up
