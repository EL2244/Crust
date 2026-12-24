import Refine.SeedEngine.Proof.Lam.Calls
import Refine.SeedEngine.Proof.Lam.Product
import Refine.SeedEngine.Proof.Lam.Star
/-! # The claims on the check ring modulo 2^n -/
namespace Refine.SeedEngine.Proof
open Polys

theorem inLam_holds : InLam := fun W n h1 hn =>
  ⟨lam_zero _, fun a b => ⟨lam_plus a b n hn, lam_minus a b n hn, lam_times a b n hn⟩, fun h _ _ _ g => lam_draw W n h g,
    fun e _ he => ⟨lam_powers W e he n h1 hn, fun z hz => ⟨fun a => lam_embed he.1 z a n h1 hn hz,
      fun planes count a hp ha => lam_pack he.1 z planes count a n h1 hn hz hp ha⟩⟩⟩
theorem products_holds : Products := fun W e _ he n =>
  ⟨fun out x y _ ho hx hy => add_product_spec W e he n out x y ho hx hy, fun x s _ _ hp hc hs hx => star_spec W e he n x s hp hc hs hx⟩

end Refine.SeedEngine.Proof
