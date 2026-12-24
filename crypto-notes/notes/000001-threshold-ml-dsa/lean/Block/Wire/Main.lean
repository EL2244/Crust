import Block.Proof.Wire
import Block.Main
import Common.Channels.Main
/-! # The theorems on blocks on real messages -/
namespace Block.Wire.Main

theorem on_wire : OnWire := onWire_of Common.Channels.forgeries
theorem to_signer : ToSigner := toSigner_of on_wire online
theorem composes : Wire.Composes := Wire.composes_of on_wire Block.composes
theorem secure_on_wire : Wire.Lines := Wire.lines_of on_wire Block.secure Block.secure_wide
theorem views_encode : Encodes := encodes
end Block.Wire.Main
