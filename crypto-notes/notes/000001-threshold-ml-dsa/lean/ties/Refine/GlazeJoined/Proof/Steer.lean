import Refine.GlazeJoined.Proof.Group
import Refine.GlazeJoined.Proof.Steer.Whole
/-! # Steering -/
namespace Refine.GlazeJoined
open Aeneas.Std.WP

theorem steers : Steers := fun _ r p A f Φ hr hk hf h1 h2 =>
  spec_mono (Steers.new_spec r (Steers.facts hr) p A hk.matrix ⟨hf.1 ▸ hf.2.2.1, hf.2.2.2⟩ f Φ ⟨h1, h2⟩) fun _ h => Steers.steer_spec h.2
theorem picks : Picks := fun f _ _ _ Φ mu x T =>
  Steers.picks_ok _ (Glaze.Steer.tau_le f) (show (Mldsa.par (Glaze.setOf f)).lambda / 4 ≤ 64 by cases f <;> decide) Φ mu x T

end Refine.GlazeJoined
