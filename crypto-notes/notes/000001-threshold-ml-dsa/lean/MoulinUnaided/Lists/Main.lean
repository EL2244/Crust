import MoulinUnaided.Proof.Lists.Quantum
import MoulinUnaided.Witness.Lists
import MoulinUnaided.Proof.Lists.RelayRun
import Moulin.IdealSigner.Main
/-! # The theorems on requests that name a list of attempts -/
namespace MoulinUnaided.Lists.Main

theorem to_core : ToCore := toCore_holds
theorem same_view : SameView := sameView
theorem cheap : Cheap := Lists.cheap
theorem composes : Composes := secure_of
theorem secure : Secure := secure_of Moulin.IdealSigner.secure_classical
theorem played : Played := Lists.played
theorem covers : Covers := Lists.covers
theorem unlisted : Unlisted := unlisted_counts
theorem secure_quantum : QuantumSecure := quantumSecure_of Moulin.IdealSigner.secure_quantum Moulin.IdealSigner.at_stock
theorem figure : Figure := figure_of Moulin.IdealSigner.secure_quantum Moulin.IdealSigner.in_numbers
theorem added_terms : QuantumSmall := quantumSmall
theorem takes : Takes := Lists.takes
theorem refuses : Refuses := Lists.refuses
theorem forges : Forges := Lists.forges
theorem delivers : Relay.Delivers := Relay.delivers
end MoulinUnaided.Lists.Main
