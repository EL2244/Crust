import Graupel.Keygen.Program.Proof.Fits
import Graupel.Keygen.Program.Proof.Gives
import Graupel.Keygen.Program.Proof.Joined
/-! # Graupel's key generation on the engine: top theorems -/
namespace Graupel.Keygen.Program.Main

theorem layout_fits : Fits := fits
theorem program_gives : Gives := gives
theorem first_session : First := first
theorem on_network : OnNetwork := onNetwork fits gives
theorem on_wire : OnWire := onWire fits gives
theorem network_counts : Counted := @counted
theorem wire_counts : CountedWire := @countedWire
end Graupel.Keygen.Program.Main
