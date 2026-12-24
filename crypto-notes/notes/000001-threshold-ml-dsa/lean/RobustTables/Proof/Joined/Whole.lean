import RobustTables.Proof.Joined.Whole.Join
import RobustTables.Proof.Joined.Whole.Real
import RobustTables.Proof.Joined.Whole.Feigned
import RobustTables.Proof.Joined.Whole.Tables
import RobustTables.Proof.Joined.Whole.Blind
import RobustTables.Proof.Joined.Whole.Counts
import RobustTables.Proof.Joined.Whole.Clashes
import RobustTables.Proof.Joined.Whole.Guesses
import RobustTables.Proof.Joined.Whole.Faithful
import RobustTables.Proof.Joined.Whole.Fits
import RobustTables.Proof.Joined.Whole.TrueClaims
import RobustTables.Proof.Joined.Whole.TrueRuns
import RobustTables.Proof.Joined.Whole.RanStays
import RobustTables.Proof.Joined.Whole.RearStays
import RobustTables.Proof.Joined.Whole.KeepsBatch
import RobustTables.Proof.Joined.Whole.KeepsMove
import RobustTables.Proof.Joined.Whole.KeepsRun
import RobustTables.Proof.Joined.Whole.OnMove
import RobustTables.Proof.Joined.Whole.OnSmall
import RobustTables.Proof.Joined.Whole.OnProve
import RobustTables.Proof.Joined.Whole.OnAnswer
import RobustTables.Proof.Joined.Whole.OnSign
import RobustTables.Proof.Joined.Whole.OnPoint
import RobustTables.MainChain

/-! # All tools on messages, with joined accounts: the step on accounts, signatures and pair keys -/
namespace RobustTables.Whole.Knit
open Hop

theorem joinedWholeStep : JoinedWholeStep :=
  have batch := keepsBatch_of faithful rearStays ranStays
  have move := keepsMove_of ranStays
  wholeStep_of real Hop.feigned (logs_of early tables clashes guesses batch (onMove_of blind batch move (keepsRun_of rearStays)) onSmall
    (onProve_of fits trueClaims trueRuns) (onAnswer_of fits) (onSign_of move) onPoint) counts
theorem onJoinedWhole : OnJoinedWhole := onWhole_of joinedWholeStep MainChain.onChain

end RobustTables.Whole.Knit
