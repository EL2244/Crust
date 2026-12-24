import Refine.Ogive.Proof.Agrees.Chain
import Refine.Ogive.Proof.Agrees.Decodes
import Refine.Ogive.Proof.Agrees.Gates
import Refine.Ogive.Proof.Agrees.Joins
import Refine.Ogive.Proof.Agrees.Pads
import Refine.Ogive.Proof.Agrees.Stage
import Refine.Ogive.Proof.Circuit.Masses
import Refine.Ogive.Witness.Chain
/-! # What parties on agreeing states give the coordinator, in the specification -/
namespace Refine.Ogive.Agrees

theorem decodes : Decodes := Ogive.decodes
theorem commits : Commits := Ogive.commits
theorem unpads : Unpads := Ogive.unpads
theorem joins : Joins := Joined.joins
theorem locks : Locks := Ogive.locks
theorem ungates : Ungates := Ogive.ungates
theorem blocksMet : BlocksMet := Ogive.blocksMet
theorem opens : Opens := Ogive.opens
theorem adds : Adds := Ogive.adds
theorem scoringMet : ScoringMet := Ogive.scoringMet
theorem begins : Begins := Chain.begins
theorem follows : Follows := Chain.follows
theorem chainMet : ChainMet := Witness.chainMet
theorem massed : Massed := Circ.massed

end Refine.Ogive.Agrees
