import MoulinUnaided.Carries.Proof.Played.EngineRelayed
import MoulinUnaided.Carries.Proof.Played.Whole
import MoulinUnaided.OneKey.Played
/-! # The theorems on the run through the whole game -/
namespace MoulinUnaided

theorem network_playsC : EngineWire.Played.RelayedC := EngineWire.Played.relayedC
theorem network_resharesC : EngineWire.Played.RehandedC := EngineWire.Played.rehandedC
theorem whole_deliversC : OneKey.Played.DeliversC := OneKey.Played.deliversC EngineWire.Played.playsC
theorem whole_forcedC : OneKey.Played.ForcedC := OneKey.Played.forcesC EngineWire.Played.playsC
theorem whole_neededC : OneKey.Played.NeededC := OneKey.Played.neededC
theorem whole_watchedC : OneKey.Played.WatchedC := OneKey.Played.sameC
end MoulinUnaided
