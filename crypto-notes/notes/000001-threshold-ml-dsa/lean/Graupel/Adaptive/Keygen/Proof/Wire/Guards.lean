import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Speaks
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Others
/-! # The hidden cells stay unread, and echoes and openings hold but for a guess -/
namespace Graupel.Adaptive.Keygen.Wire
theorem guards : Guards := Guard.guards_of Guard.others Guard.orders
end Graupel.Adaptive.Keygen.Wire
