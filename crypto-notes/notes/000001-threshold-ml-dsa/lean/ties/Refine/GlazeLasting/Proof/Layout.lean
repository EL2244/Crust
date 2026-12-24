import Refine.GlazeLasting.Proof.Coin.Layout
/-! # The layout meets its laws -/
namespace Refine.GlazeLasting
open Coin

theorem Layout.claim : Layout.Claim := fun w =>
  { new := Coin.new_spec w
    counts := fun h => ⟨Coin.coins_spec h, Coin.sources_spec h, Coin.masks_spec h, Coin.squares_spec h, Coin.used_spec h, Coin.count_spec h, Coin.clone_eq⟩
    plain := fun h => Coin.plain_spec h
    mu := fun h b j hb hj => Coin.mu_spec h b j (((Layout.mu_lt hb hj).le.trans h.fits.used_le).trans (by decide))
    openings := fun h => Coin.openings_spec h
    plan := fun h => Coin.plan_spec h }

end Refine.GlazeLasting
