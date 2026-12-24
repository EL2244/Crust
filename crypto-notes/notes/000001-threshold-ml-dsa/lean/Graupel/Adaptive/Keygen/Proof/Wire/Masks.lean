import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Ends
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Others
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Own
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Stores
/-! # The layer hides the secrets of h in the game with one party -/
namespace Graupel.Adaptive.Keygen.Wire
theorem masks : Masks := Hide.masks_of Hide.others Hide.own Hide.stores
end Graupel.Adaptive.Keygen.Wire
