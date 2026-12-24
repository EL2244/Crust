import Refine.GlazeLasting.Proof.Lanes.New
import Refine.GlazeLasting.Proof.Lanes.Gaps
/-! # The lanes and the claims of a call compute the text -/
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting

theorem Lanes.claim : Lanes.Claim := fun _ =>
  { new := Lanes.new_runs'
    count := fun h => by
      have := h.fits.squares_le; have := Coin.lanes_val
      unfold claims.Lanes.count
      step with Coin.squares_spec h as ⟨i, hi⟩
      exact spec_mono (Usize.mul_spec (by have := usize_big; simp; omega)) fun r hr => by simp [hr, hi]
    shares := Lanes.shares_ok
    claims := Lanes.claims_ok }

end Refine.GlazeLasting
