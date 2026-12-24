import Graupel.Adaptive.Keygen.Proof.All
import Graupel.Adaptive.Keygen.Proof.Back.Costs
import Graupel.Adaptive.Keygen.Proof.Back.Eager
import Graupel.Adaptive.Keygen.Proof.Back.Ends
import Graupel.Adaptive.Keygen.Proof.Back.Figures
import Graupel.Adaptive.Keygen.Proof.Back.Gathers
import Graupel.Adaptive.Keygen.Proof.Back.Hosts
import Graupel.Adaptive.Keygen.Proof.Back.Laws
import Graupel.Adaptive.Keygen.Proof.Back.Long
import Graupel.Adaptive.Keygen.Proof.Back.Lowers
import Graupel.Adaptive.Keygen.Proof.Back.Mirrors
import Graupel.Adaptive.Keygen.Proof.Back.Parts
import Graupel.Adaptive.Keygen.Proof.Back.Rare
import Graupel.Adaptive.Keygen.Proof.Back.Reaches
import Graupel.Adaptive.Keygen.Proof.Back.Reads
import Graupel.Adaptive.Keygen.Proof.Back.Rounds
import Graupel.Adaptive.Keygen.Proof.Back.Standard
import Graupel.Adaptive.Keygen.Proof.Back.Tables
import Graupel.Adaptive.Keygen.Proof.Back.Tails
/-! # Graupel with no dealer under adaptive corruption: the guess leaves the term on key-only forgery -/
namespace Graupel.Adaptive.Keygen.WayBack
open Back
theorem unforgeable : Back.WayBack := wayBack_of Back.parts All.oneParty reaches rounds tables (long ends) tails ends eager lowers hosts laws
  Back.mirrors gathers Keygen.Whole.tailMatrix
theorem from_standard : Back.FromStandard := fromStandard_of unforgeable
theorem costs : Back.Costs := Back.costs
theorem figures : Back.Figures := Back.figures
theorem reads : Back.Reads := Back.reads_of unforgeable
theorem rare : Back.Rare := Back.rare
theorem at_rare : Back.AtRare := Back.atRare
end Graupel.Adaptive.Keygen.WayBack
