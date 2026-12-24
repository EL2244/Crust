import Ogive.Proof.Pairs.Partial
import Ogive.Proof.Pairs.MatchJoin
import Ogive.Proof.Pairs.MatchSmall
import Ogive.Proof.Pairs.MatchBlockCommit
import Ogive.Proof.Pairs.MatchBlockOpen
import Ogive.Proof.Pairs.MatchList
import Ogive.Proof.Pairs.MatchFlag
import Ogive.Proof.Pairs.MatchFlagCall
/-! # Two pairs: a win of the game is a win of the front against the core -/
namespace Ogive.Pairs
open Ogive.Pairs.Sym Ogive.Pairs.Sym.Fit in
theorem frontStep : FrontStep := frontStep_of_match (match_of holdsSmall holdsCommit holdsOpen holdsList holdsFlags holdsCall)
end Ogive.Pairs
