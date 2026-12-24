import Gyre.Circuit.Released.Proof.Cover
import Gyre.Circuit.Main
import Gyre.Online.Released.Main
/-! # The box game that counts finished attempts: the theorems -/
namespace Gyre.Circuit.Released

theorem reduces : Reduces := reduces_of Main.prepares Main.generates
theorem covers : Covers := covers_box
theorem unforgeable : Unforgeable := fun H E N L 𝒜 hN hL =>
  have starts := (reduces H E 𝒜).2 N hN
  ⟨(reduces H E 𝒜).1.trans (Online.Released.unforgeable H E N L _ starts hL),
    Online.asksOnce' _ L N _ (Online.Released.reduces H E N _ starts).2⟩
end Gyre.Circuit.Released
