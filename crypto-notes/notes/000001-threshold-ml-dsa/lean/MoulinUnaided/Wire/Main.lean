import MoulinUnaided.Proof.Wire
import MoulinUnaided.Main
import Common.Channels.Main
/-! # The theorems on real messages -/
namespace MoulinUnaided

theorem on_wire : OnWire := onWire_of Common.Channels.forgeries
theorem wire_to_signer : WireToSigner := wireToSigner_of on_wire online
theorem wire_secure : Secure → WireSecure := wireSecure_of on_wire
theorem views_encode : Encodes := encodes
end MoulinUnaided
