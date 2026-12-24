import Consensus.Proof.Safety
import Consensus.Proof.Standard
import Consensus.Proof.Core
import Consensus.Proof.Cost
import Consensus.Proof.Layers
import Consensus.Proof.Group
import Consensus.Proof.Strict
import Consensus.Proof.Claimed
import Consensus.Proof.Proved
import Consensus.Proof.Wide.Safety
import Consensus.Proof.Items
/-! The top theorems on lists of votes. -/
namespace Consensus

theorem manyKeys : ManyKeys := many_keys
theorem allTrusted : AllTrusted := all_trusted
theorem fewQueries : FewQueries := few_queries
theorem stockVerifier : StockVerifier := stock_verifier
theorem otherUses : OtherUses := other_uses
theorem safety : Safety := safety_of_core core
theorem strictTrusted : StrictTrusted := strict_trusted
theorem strictSafety : StrictSafety := strict_safety
theorem finalityOfTrusted : Finality := finality
theorem accountable : Accountable := accountable_lists
theorem safetyByGuess : SafetyByGuess := guess_of_safety safety
theorem safetyOnAverage : SafetyOnAverage := average_of_safety safety
theorem standardSafety : StandardSafety := standard_of_safety safety
theorem layered : Layered := layered_of_safety safety
theorem paired : Paired := paired_of_safety safety
theorem lastingSafety : Lasting := lasting
theorem sideClient : SideClient := side_client
theorem groupClient : GroupClient := group_client
theorem groupList : GroupList := group_list
theorem claimedSafety : Claimed.Safety := Claimed.safety_claimed
theorem claimedAllTrusted : Claimed.AllTrusted := Claimed.all_trusted
theorem provedSafety : Proved.Safety := Proved.safety_proved
theorem provedFewCalls : Proved.FewCalls := Proved.few_calls
theorem wideSafety : Wide.Safety := Wide.safety
theorem wideAllTrusted : Wide.AllTrusted := Wide.all_trusted
theorem jointSafety : JointSafety := joint_safety
theorem startSafety : StartSafety := start_safety
theorem provedStart : Proved.StartSafety := Proved.start_proved
theorem wideStart : Wide.StartSafety := Wide.start_safety
theorem wideQueries : Wide.FewQueries := Wide.few_queries
theorem onceFrom : OnceFrom := once_from
theorem fromJoins : FromJoins := from_joins
theorem enteredFrom : EnteredFrom := entered_from
theorem itemSafety : Items.Safety := Items.safety_items
theorem itemQueries : Items.FewQueries := Items.few_queries
theorem postedKeys : Items.PostedKeys := Items.posted_keys
theorem approvals : Items.Approvals := Items.approvals

end Consensus
