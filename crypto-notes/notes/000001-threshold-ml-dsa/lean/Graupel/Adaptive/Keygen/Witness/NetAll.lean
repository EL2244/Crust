import Graupel.Adaptive.Keygen.Witness.NetTop
import Graupel.Adaptive.Keygen.Witness.NetClose
import Graupel.Adaptive.Keygen.Witness.NetCloseCounts
/-! # Witnesses for the game on the lattice engine -/
namespace Graupel.Adaptive.Keygen.Net.Control
theorem reached : Reached := reached_of closes capped
theorem claims : Claims := ⟨reached, shows, waits, apart_holds⟩
end Graupel.Adaptive.Keygen.Net.Control
