import Refine.StatelessKeygen.Field
/-! # The ring of the check is a field -/
namespace Refine.StatelessKeygen
open Common

/-- K is the field with q^16 elements. -/
def IsExtension : Prop := IsField K ∧ Nat.card K = q ^ 16

end Refine.StatelessKeygen
