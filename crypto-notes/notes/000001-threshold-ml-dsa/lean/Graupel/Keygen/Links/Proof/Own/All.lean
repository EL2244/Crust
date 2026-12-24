import Graupel.Keygen.Links.Joined.Main
import Graupel.Keygen.Links.Proof.Own.Follows
import Graupel.Keygen.Links.Proof.Own.Opens
import Graupel.Keygen.Links.Proof.Own.Stores
import Graupel.Keygen.Links.Proof.Own.Quiet
import Graupel.Keygen.Links.Proof.Own.Sound
import Graupel.Keygen.Links.Proof.Own.Later
import Graupel.Keygen.Links.Proof.Own.Top
/-! # The claims on the game with no hand-over, with no step left open -/
namespace Graupel.Keygen.Links.Own.All
theorem passes : Passes := Own.passes opens stores (follows MoulinUnaided.EngineWire.Probed.sounding quiets laters)
theorem toEngine : ToEngine := Own.toEngine passes Main.derives splits Cut.compiles
theorem counts : Counts := Own.counts Cut.sameMoves Main.guess_costs Main.costs
theorem holds {b} (h : Program.Dealerless.Holds b) : Holds b :=
  Own.holds toEngine Main.guess Main.on_random Cut.sameMoves Main.guess_costs Main.costs h
theorem secure : Secure := Own.secure toEngine Main.guess Main.on_random Cut.sameMoves Main.guess_costs Main.costs
theorem fromStandard : FromStandard := Own.fromStandard toEngine Main.guess Main.on_random Cut.sameMoves Main.guess_costs Main.costs
end Graupel.Keygen.Links.Own.All
