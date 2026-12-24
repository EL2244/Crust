import MoulinUnaided.Proof.Played.Whole
import MoulinUnaided.Proof.Played.Engine
import MoulinUnaided.Proof.Played.EngineRelayed
import MoulinUnaided.Proof.Played.ValuesCounts
/-! # The theorems on the run through the whole game -/
namespace MoulinUnaided

theorem network_plays : EngineWire.Played.Relayed := EngineWire.Played.relayed
theorem network_reshares : EngineWire.Played.Rehanded := EngineWire.Played.rehanded
theorem network_movable : EngineWire.Played.Movable := EngineWire.Played.movable
theorem whole_delivers : OneKey.Played.Delivers := OneKey.Played.delivers EngineWire.Played.plays
theorem whole_forced : OneKey.Played.Forced := OneKey.Played.forces EngineWire.Played.plays
theorem whole_needed : OneKey.Played.Needed := OneKey.Played.needed
theorem whole_watched : OneKey.Played.Watched := OneKey.Played.same
theorem whole_forges : OneKey.Played.Forges := OneKey.Played.forges EngineWire.Played.plays
theorem whole_made : OneKey.Played.Made := OneKey.Played.made_of EngineWire.Played.plays
theorem whole_numbers : OneKey.Played.Numbers := OneKey.Played.numbers
theorem whole_meets : OneKey.Played.Meets := OneKey.Played.meets
end MoulinUnaided
