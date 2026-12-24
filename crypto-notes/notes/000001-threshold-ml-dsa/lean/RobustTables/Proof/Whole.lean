import RobustTables.Proof.Whole.Join
import RobustTables.Proof.Whole.Real
import RobustTables.Proof.Whole.Feigned
import RobustTables.Proof.Whole.Tables
import RobustTables.Proof.Whole.Blind
import RobustTables.Proof.Whole.Counts
import RobustTables.Proof.Whole.Clashes
import RobustTables.Proof.Whole.Guesses
import RobustTables.Proof.Whole.Faithful
import RobustTables.Proof.Whole.Fits
import RobustTables.Proof.Whole.TrueClaims
import RobustTables.Proof.Whole.TrueRuns
import RobustTables.Proof.Whole.RanStays
import RobustTables.Proof.Whole.RearStays
import RobustTables.Proof.Whole.KeepsBatch
import RobustTables.Proof.Whole.KeepsMove
import RobustTables.Proof.Whole.KeepsRun
import RobustTables.Proof.Whole.OnMove
import RobustTables.Proof.Whole.OnSmall
import RobustTables.Proof.Whole.OnProve
import RobustTables.Proof.Whole.OnAnswer
import RobustTables.Proof.Whole.OnSign
import RobustTables.Proof.Whole.OnPoint

/-! # All tools on messages: the step on accounts, signatures and pair keys -/
namespace RobustTables.Whole
open Hop

theorem wholeStep : WholeStep :=
  have batch := keepsBatch_of faithful rearStays ranStays
  have move := keepsMove_of ranStays
  wholeStep_of real Hop.feigned (logs_of early tables clashes guesses batch (onMove_of blind batch move (keepsRun_of rearStays)) onSmall
    (onProve_of fits trueClaims trueRuns) (onAnswer_of fits) (onSign_of move) onPoint) counts

end RobustTables.Whole
