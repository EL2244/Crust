import Ogive.Proof.Pairs.Split
import Ogive.Proof.Pairs.Real
import Ogive.Proof.Pairs.Counts
import Ogive.Proof.Pairs.Books
import Ogive.Proof.Pairs.Bare
import Ogive.Proof.Pairs.Once
import Ogive.Proof.Pairs.Tie
import Ogive.Proof.Pairs.Cells
import Ogive.Proof.Pairs.DeadTop
import Ogive.Proof.Pairs.GoodJoin
import Ogive.Proof.Pairs.KeepCommit
import Ogive.Proof.Pairs.KeepOpen
import Ogive.Proof.Pairs.KeepTake
import Ogive.Proof.Pairs.KeepList
import Ogive.Proof.Pairs.KeepA
import Ogive.Proof.Pairs.KeepFlags
import Ogive.Proof.Pairs.KeepCall
/-! # Two pairs: all steps but the match with the front -/
namespace Ogive.Pairs.Sym
theorem moves : Moves := moves_of keepsSmall keepsCommit keepsOpen keepsTake keepsList keepsA keepsFlags keepsCall
theorem frontStep_of_match (fits : Match) : FrontStep :=
  frontStep_of split books moves counts real bare_le cells_le once_le dead_le fits tie
end Ogive.Pairs.Sym
