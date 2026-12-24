import Refine.GlazeJoined.Proof.Numbers.Sizes
import Refine.GlazeJoined.Proof.Numbers.Coin
/-! # The numbers of the test of shortness -/

theorem Refine.GlazeJoined.Numeric.printed' : Refine.GlazeJoined.Numeric.Printed :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => by unfold Glaze.Game.Joined.Line.shape Refine.GlazeJoined.newton; rfl⟩
