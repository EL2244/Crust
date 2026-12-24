import Refine.Yedoma.Statement.Give
import Refine.Yedoma.Proof.Give.Returns
import Refine.Yedoma.Proof.Give.Forms
import Refine.Yedoma.Proof.Give.Follow
import Refine.Yedoma.Proof.Give.Dots
namespace Refine.Yedoma.Proof
theorem giveFollows : Sign.GiveFollows := Give.giveFollows
theorem giveReturns : Sign.GiveReturns := Give.giveReturns
theorem givesForms : Sign.GivesForms := Give.givesForms
theorem givesDots : Sign.GivesDots := Sign.dots
end Refine.Yedoma.Proof
