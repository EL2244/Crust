import MoulinUnaided.Active.Stops
import MoulinUnaided.Carries.Proof.Active.CutGuard
import MoulinUnaided.Carries.Proof.Active.StopsBound
import MoulinUnaided.Carries.Proof.Active.StopsPath
import MoulinUnaided.Carries.Proof.Tops.Active.Main
/-! # The controls on cut sides and changed ciphertexts -/
namespace MoulinUnaided
open Common.Channels

theorem uncut_passesC : EngineWire.Apart.Witness.PassesC := EngineWire.Apart.Witness.passesC
theorem cut_stopsC : EngineWire.Apart.Witness.StopsC := EngineWire.Apart.Witness.stopsC engine_apart_compilesC
theorem active_goesC : Active.Played.GoesC := Active.Played.goesC engine_forgetsC named_readers
theorem active_suitsC : Active.Played.SuitsC := Active.Played.suitsC
theorem active_stopsC : Active.Played.StopsC :=
  Active.Played.stopsC crossed_keys named_readers engine_forgetsC apart_realizes Joined.noName apart_same_calls engine_apart_compilesC
end MoulinUnaided
