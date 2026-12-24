import Aggregate.Unregistered.Proof.Key.BlockAll
import Aggregate.Unregistered.Proof.Key.Sig
import Aggregate.Unregistered.Proof.Key.WideSound

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Wide Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

theorem wide_sound : WideSound := wide_sound_of block_all.2.1 sig_sound

end Aggregate.Circuit.Unregistered
