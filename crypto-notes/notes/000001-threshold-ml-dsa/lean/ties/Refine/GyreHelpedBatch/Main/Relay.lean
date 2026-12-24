import Refine.GyreHelpedBatch.Proof.RelayFinal
import Refine.GyreHelpedBatch.Proof.RelayParties
import Refine.GyreHelpedBatch.Main.Pack
/-! # Top theorems on the coordinator's calls -/
namespace Refine.GyreHelpedBatch

theorem relays : Relays := Relay.relays_of packs
theorem delivers : Delivers := Relay.delivers_hold
theorem deliversKeys : DeliversKeys := Relay.deliversKeys_hold
theorem partiesSend : PartiesSend := Relay.partiesSend_hold
theorem partiesRead : PartiesRead := Relay.partiesRead_hold
theorem dealtAsSent : DealtAsSent := Relay.dealtAsSent_holds
end Refine.GyreHelpedBatch
