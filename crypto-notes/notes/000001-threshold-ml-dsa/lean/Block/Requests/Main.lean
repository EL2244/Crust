import Block.Requests.Proof.Quantum
import Block.Requests.Witness
import Block.Requests.Proof.RelayRun
/-! # The theorems on requests that list attempts of a block -/
namespace Block.Requests.Main

theorem to_core : ToCore := toCore_holds
theorem same_view : SameView := sameView
theorem cheap : Cheap := Requests.cheap
theorem composes : Composes := Requests.composes
theorem secure : Lines := lines
theorem in_numbers : Figure := figure
theorem larger : Larger := Requests.larger
theorem played : Played := Requests.played
theorem covers : Covers := Requests.covers
theorem unlisted : Unlisted := unlisted_counts
theorem secure_quantum : QuantumLines := quantumLines
theorem added_terms : QuantumSmall := quantumSmall
theorem takes : Takes := Requests.takes
theorem refuses : Refuses := Requests.refuses
theorem forges : Forges := Requests.forges
theorem delivers : Relay.Lines := Relay.lines
end Block.Requests.Main
