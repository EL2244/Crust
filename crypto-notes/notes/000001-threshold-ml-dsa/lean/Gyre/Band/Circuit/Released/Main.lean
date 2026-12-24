import Gyre.Band.Circuit.Released.Proof.Cover
import Gyre.Band.Circuit.Main
import Gyre.Band.Released.Main
/-! # Wide masks, in the box game that counts finished attempts: the theorems -/
namespace Gyre.Band.Circuit.Released

theorem reduces : Reduces := reduces_of Main.prepares Gyre.Circuit.generates
theorem covers : Covers := covers_box
theorem unforgeable : Unforgeable := fun H E N L 𝒜 hN hL =>
  have starts := (reduces H E 𝒜).2 N hN
  ⟨(reduces H E 𝒜).1.trans (Band.Released.unforgeable H E N L _ starts hL),
    Band.asksOnce' _ L N _ (Band.Released.reduces' H E N _ starts).2⟩
end Gyre.Band.Circuit.Released
