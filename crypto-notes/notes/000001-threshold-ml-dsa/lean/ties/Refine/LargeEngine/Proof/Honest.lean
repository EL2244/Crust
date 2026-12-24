import Refine.LargeEngine.Proof.Honest.Seven
import Refine.LargeEngine.Statement.Honest
import Refine.LargeEngine.Proof.Honest.Groups
import Refine.LargeEngine.Proof.Honest.Macs
import Refine.LargeEngine.Proof.Honest.Pads
import Refine.LargeEngine.Proof.Honest.Pairs
import Refine.LargeEngine.Proof.Honest.Met
namespace Refine.LargeEngine

theorem macsPass_holds : MacsPass := Proof.Ends.macsPass
theorem listPasses_holds : ListPasses := Proof.Lists.listPasses
theorem padsCancel_holds : PadsCancel := Proof.Ends.padsCancel
theorem pairsAgree_holds : PairsAgree := Proof.Ends.pairsAgree
theorem groupsAgree_holds : GroupsAgree := Proof.Threes.groupsAgree
theorem jointMatched_holds : JointMatched := Proof.Ends.jointMatched
theorem setUpsMet_holds : SetUpsMet := Proof.Ends.setUpsMet
theorem listMet_holds : ListMet := Proof.Lists.listMet

end Refine.LargeEngine
