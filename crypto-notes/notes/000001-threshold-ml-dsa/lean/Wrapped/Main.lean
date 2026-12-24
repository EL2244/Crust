import Wrapped.Proof.Top
import Wrapped.Proof.Full
import Wrapped.Proof.Asks
/-! # Wrapped responses: the shared lemma -/
namespace Wrapped

theorem claim : Claim := claim_of
theorem full' : Full := full_of
theorem asks' : Asks := fun P H expandA N L B hB pk => P.asks H expandA N L B hB pk
end Wrapped
