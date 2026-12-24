import Graupel.Proof.Layer.All
import Graupel.Proof.TwoSignSetCount
noncomputable section
namespace Graupel.Proof.Two.Sign
open Common
theorem hop7 : Hop7 := SetAt.hop7
theorem hop8 : Hop8 := fun C E B v bounds =>
  chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (SetAt.tried_drop C E .set _ B) _) le_rfl (SetAt.near C E Hops.tools B v bounds)
end Graupel.Proof.Two.Sign
