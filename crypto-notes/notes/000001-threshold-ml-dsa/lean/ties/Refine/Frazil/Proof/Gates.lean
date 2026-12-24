import Refine.Frazil.Proof.Gates.Starts
import Refine.Frazil.Proof.Gates.Values
/-! # The values of the circuits, and the builder

values_holds stands in the file Values. -/
namespace Refine.Frazil.Tables.Proof
theorem atBuilder_holds [frazil.Ext] : AtBuilder := fun W => ⟨builderComputes W, builderStarts W, builderKeeps W⟩
end Refine.Frazil.Tables.Proof
