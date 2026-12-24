import Ml87.Nilas.Proof.UHandsFirst
import Ml87.Nilas.Proof.UHandsLast
import Ml87.Nilas.Proof.UHandsOnStep
import Ml87.Nilas.Proof.UHandsOffStep
-- A copy of `Nilas.Proof.UHandsAll` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D -/
namespace Nilas.U
/-- **Step D.** With signer `u` real, the game in which run `u` draws its secrets when it shows them is at most the game in
which run `u` is a target. -/
theorem hands : Hands :=
  Hands.hands_of (fun _ _ _ => Hands.offStep) (fun _ _ _ => Hands.onStep) (fun _ _ _ => Hands.firstSame) fun _ _ _ => Hands.lastSame
end Nilas.U
