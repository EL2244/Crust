import GyreHelped.Statement.Prep
import Wrapped.Proof.Asks
/-! # The reduction asks for at most one signature for each attempt

The count holds for any wrapped preprocessing (`Wrapped.Prep.asks`), and helped Gyre is one. -/
namespace GyreHelped
/-- **One call.** The reduction to the stock signer for helped Gyre asks for at most one signature for each attempt. -/
theorem asks : Asks := fun H expandA N L B hB pk => prep.asks H expandA N L B hB pk
end GyreHelped
