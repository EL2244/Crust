import MoulinUnaided.Proof.WireKeys.Started
import MoulinUnaided.Wire.Main
import MoulinUnaided.Witness.Exchanges
import MoulinUnaided.Witness.WireForges
import MoulinUnaided.Main
/-! # The theorems on the keys of real messages -/
namespace MoulinUnaided

theorem wire_one_key : WireOneKey := WireKeys.oneKey_of on_wire Common.Channels.many_keys
theorem wire_exchanged : WireExchanged := WireKeys.exchanged_of wire_one_key Common.Channels.many_keys Common.Channels.pair_keys
theorem exchanges_to_ideal : Exchanges.ToIdeal := Exchanges.toIdeal_of Common.Channels.many_keys Common.Channels.pair_keys
theorem exchanges_compose : Exchanges.Composes := fun h => Exchanges.secure_of exchanges_to_ideal wire_one_key (composes h)
theorem exchange_opens : Witness.Opens := Witness.opens
theorem exchange_missing : Witness.Missing := Witness.missing
theorem wire_forges : Controls.Wire.Forges := Controls.Wire.forges
end MoulinUnaided
