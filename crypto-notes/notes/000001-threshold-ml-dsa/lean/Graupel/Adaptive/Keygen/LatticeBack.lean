import Graupel.Adaptive.Keygen.WayBack
import Graupel.Adaptive.Keygen.Proof.NetBack.Carries
import Graupel.Adaptive.Keygen.Proof.NetBack.Costs
import Graupel.Adaptive.Keygen.Proof.NetBack.Figures
import Graupel.Adaptive.Keygen.Proof.NetBack.Gathers
import Graupel.Adaptive.Keygen.Proof.NetBack.Join
import Graupel.Adaptive.Keygen.Proof.NetBack.Natives
import Graupel.Adaptive.Keygen.Proof.NetBack.Parts
import Graupel.Adaptive.Keygen.Proof.NetBack.Readings.Widens
import Graupel.Adaptive.Keygen.Proof.NetBack.Standard
/-! # Graupel with no dealer under adaptive corruption, on the lattice engine: the guess leaves the term on key-only forgery -/
namespace Graupel.Adaptive.Keygen.LatticeBack
open Back
theorem unforgeable : NetBack.WayBack := NetBack.wayBack_of NetBack.parts
  (NetBack.gathers_of (NetBack.natives_of Moulin.Engine.Reading.tails) NetBack.ties NetBack.carries) NetBack.widens Moulin.Engine.Reading.kernels
  All.oneParty reaches rounds tables (long ends) tails ends eager lowers hosts laws Back.mirrors Keygen.Whole.tailMatrix
theorem from_standard : NetBack.FromStandard := NetBack.fromStandard_of unforgeable
theorem costs : NetBack.Costs := NetBack.costs
theorem reads : NetBack.Reads := fun T loads D E F c A qH M ε p x h1 h2 ε0 blind right u terms e => by
  have := unforgeable T T loads D E F c A qH M ε _ _ _ _ _ _ h1 le_rfl h2 ε0 blind right u fun h _ => terms h
  simpa only [NetBack.size, e, Nat.cast_one, one_mul] using this
theorem figures : NetBack.Figures := NetBack.figures
end Graupel.Adaptive.Keygen.LatticeBack
