import Graupel.Statement.Rings
/-! # Graupel's resharing: one small ring element, for the witnesses -/
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset
open scoped ENNReal

/-- The first element of the basis. -/
def first : RQ := ringElement (Pi.single 0 1)

end Graupel.Proof.Bind
