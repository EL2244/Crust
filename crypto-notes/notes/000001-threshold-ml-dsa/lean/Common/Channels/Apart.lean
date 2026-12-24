import Common.Channels.Proof.Apart.Top
import Common.Channels.Proof.Apart.Readers
import Common.Channels.Proof.Apart.Remade
import Common.Channels.Proof.Apart.Unseen
import Common.Channels.Proof.Apart.Ideal
import Common.Channels.Witness.Apart
/-! # The theorems on channels whose two sides may hold different keys -/
namespace Common.Channels

theorem named_readers : Readers := readers
theorem apart_realizes : Apart.Realizes := Apart.realizes_of (fun _ _ _ _ _ _ E => Apart.stops E) (fun _ _ _ _ _ _ E => Apart.remakes E)
  (fun _ _ _ _ _ _ E => Apart.unseen E) fun _ _ _ _ _ _ _ _ M E C win A => Apart.glueIdeal E M C win A
theorem apart_same_calls : Apart.SameCalls := Apart.sameCalls
theorem apart_stops : Witness.CutStops := Witness.cut_stops apart_realizes
end Common.Channels
