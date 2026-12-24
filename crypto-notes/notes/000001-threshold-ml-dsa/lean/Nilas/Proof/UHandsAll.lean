import Nilas.Proof.UHandsFirst
import Nilas.Proof.UHandsLast
import Nilas.Proof.UHandsOnStep
import Nilas.Proof.UHandsOffStep
/-! # Step D -/
namespace Nilas.U
/-- **Step D.** With signer `u` real, the game in which run `u` draws its secrets when it shows them is at most the game in
which run `u` is a target. -/
theorem hands : Hands :=
  Hands.hands_of (fun _ _ _ => Hands.offStep) (fun _ _ _ => Hands.onStep) (fun _ _ _ => Hands.firstSame) fun _ _ _ => Hands.lastSame
end Nilas.U
