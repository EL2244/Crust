import LowerBounds.FewVectors.Proof.Design
import LowerBounds.FewVectors.Proof.Cells
/-! # Short sharings on few vectors: the theorems -/
namespace LowerBounds.FewVectors

/-- Products and a Gram matrix give a sharing. -/
theorem design : ClaimDesign := design_holds

/-- The count by entropy. -/
theorem entropy : ClaimEntropy := entropy_holds

/-- A short sharing needs many hidden vectors. -/
theorem vectors : ClaimVectors := vectors_holds

/-- The factor on one or two vectors for a party. -/
theorem cells : ClaimCells := cells_holds

end LowerBounds.FewVectors
