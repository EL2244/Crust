import Graupel.Adaptive.Keygen.WayBack
import Graupel.Adaptive.Keygen.Proof.ManyBack.Carries
import Graupel.Adaptive.Keygen.Proof.ManyBack.Figures
import Graupel.Adaptive.Keygen.Proof.ManyBack.Gathers
import Graupel.Adaptive.Keygen.Proof.ManyBack.Join
import Graupel.Adaptive.Keygen.Proof.ManyBack.Natives
import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts
import Graupel.Adaptive.Keygen.Proof.ManyBack.Sorts
import Graupel.Adaptive.Keygen.Proof.ManyBack.Ties
import Graupel.Adaptive.Keygen.Proof.ManyBack.Widens
/-! # Graupel with no dealer under adaptive corruption, many key generations: the guess leaves the term on key-only forgery -/
namespace Graupel.Adaptive.Keygen.RunsBack
open Back
theorem unforgeable : ManyBack.WayBack := ManyBack.wayBack_of ManyBack.parts
  (ManyBack.gathers_of (ManyBack.natives_of Moulin.Engine.Reading.tails) ManyBack.ties ManyBack.carries) ManyBack.widens ManyBack.sorts
  Moulin.Engine.Reading.kernels All.oneParty reaches rounds tables (long ends) tails ends eager lowers hosts laws Back.mirrors
  Keygen.Whole.tailMatrix
theorem from_standard : ManyBack.FromStandard := ManyBack.fromStandard_of unforgeable
theorem costs : ManyBack.Costs := ManyBack.costs
theorem figures : ManyBack.Figures := ManyBack.figures
end Graupel.Adaptive.Keygen.RunsBack
