import Refine.MoulinUnaided.Strict.Proof.Played
/-! # The theorems on the code under an active network, for each set-up -/
namespace Refine.MoulinUnaided.Strict.Main

theorem same_game : SameGame := sameGame
theorem carries : Carried := carried
theorem in_numbers : Figured := figured
theorem playable : Playable := Strict.playable
end Refine.MoulinUnaided.Strict.Main
