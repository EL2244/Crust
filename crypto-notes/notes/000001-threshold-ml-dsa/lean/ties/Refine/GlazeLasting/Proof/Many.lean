import Refine.GlazeLasting.Proof.Many.Fill
import Refine.GlazeLasting.Proof.Many.Start
/-! # The calls of zq/many.rs -/
namespace Refine.GlazeLasting
open Aeneas.Std.WP

theorem Many.claim : Many.Claim := fun _ _ =>
  ⟨fun first x hs h1 hx => spec_mono (Many.head_spec none first x hs h1 hx) fun _ hr => by
      simpa [Glaze.stream, Glaze.cshake, Mldsa.labelled_eq _ _ hs.2.1] using hr,
    fun key first x hs h1 hx => spec_mono (Many.head_spec (some key) first x hs h1 hx) fun _ hr => by
      simp only [Option.isSome_some, if_true, Option.elim_some] at hr
      rwa [Mldsa.kmac_eq] at hr,
    Many.fill_spec⟩

end Refine.GlazeLasting
