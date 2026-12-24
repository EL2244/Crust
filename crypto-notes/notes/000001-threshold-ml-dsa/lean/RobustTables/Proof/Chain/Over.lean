import RobustTables.Proof.Chain.Over.Join
import RobustTables.Proof.Chain.Over.Batch
import RobustTables.Proof.Chain.Over.Fixed
import RobustTables.Proof.Chain.Over.Formed
import RobustTables.Proof.Chain.Over.First
import RobustTables.Proof.Chain.Over.Entered
import RobustTables.Proof.Chain.Over.KeepsL
import RobustTables.Proof.Chain.Over.KeepsR
import RobustTables.Proof.Chain.Over.Grounds
import RobustTables.Proof.Chain.Over.Replies
import RobustTables.Proof.Chain.Over.Offer
import RobustTables.Proof.Chain.Over.Reply
import RobustTables.Proof.Chain.Over.List

/-! # From the functionality to ideal batches, under the run on own points -/
namespace RobustTables.Chain
open Onto

theorem overRuns : OverRuns :=
  Onto.over_of fixedGames formed first entered (onBatch_of keepsL keepsR) (onOffer_of grounds) (onReply_of grounds) (onList_of replies)

end RobustTables.Chain
