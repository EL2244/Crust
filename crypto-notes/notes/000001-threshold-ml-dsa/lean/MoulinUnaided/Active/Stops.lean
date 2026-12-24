import MoulinUnaided.Active.Main
import MoulinUnaided.Proof.Active.StopsBound
import MoulinUnaided.Proof.Active.StopsPath
/-! # The controls on cut sides and changed ciphertexts -/
namespace MoulinUnaided
open Common.Channels

theorem uncut_passes : EngineWire.Apart.Witness.Passes := EngineWire.Apart.Witness.passes
theorem cut_stops : EngineWire.Apart.Witness.Stops := EngineWire.Apart.Witness.stops engine_apart_compiles
theorem active_goes : Active.Played.Goes := Active.Played.goes engine_forgets named_readers
theorem active_suits : Active.Played.Suits := Active.Played.suits
theorem active_stops : Active.Played.Stops :=
  Active.Played.stops crossed_keys named_readers engine_forgets apart_realizes Joined.noName apart_same_calls engine_apart_compiles
end MoulinUnaided
