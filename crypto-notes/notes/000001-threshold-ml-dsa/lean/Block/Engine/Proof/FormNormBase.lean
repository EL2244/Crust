import Block.Engine.Proof.FactsMapsQuad
import Block.Engine.Proof.Simulator
import Moulin.Proof.Engine.FormNormBase
open Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.Lengths.squared lenSq)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {ι κ : Type}
attribute [local irreducible] co poly lenSq

namespace Lengths

theorem squared_22 : 1355379 * 10 ^ 29 ≤ squared 22 187917426909946968 ∧ squared 22 187917426909946968 ≤ 2 ^ 290 := by decide +kernel
theorem squared_45 : 1400272 * 10 ^ 68 ≤ squared 45 10561089071334944582554298238593092402 ∧
    squared 45 10561089071334944582554298238593092402 ≤ 2 ^ 290 := by decide +kernel
theorem squared_51 : 3004053 * 10 ^ 78 ≤ squared 51 1642492255488433999629502841505270534891003 ∧
    squared 51 1642492255488433999629502841505270534891003 ≤ 2 ^ 290 := by decide +kernel

end Lengths
end MoulinBlock.Engine.Hiding
