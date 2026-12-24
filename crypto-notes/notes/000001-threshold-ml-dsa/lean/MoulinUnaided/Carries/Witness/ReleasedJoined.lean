import MoulinUnaided.Carries.Proof.Honest.PathPlan
import MoulinUnaided.Witness.ReleasedJoined
/-! # A relayed session, for any answers of the scheme's game -/
noncomputable section
namespace MoulinUnaided.Joined.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinUnaided.Engine.Witness (relaysAtC toldBy)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay com request oracle)
open _root_.MoulinUnaided.Joined.Path (pair made loaded keygen sign go round vow built)

variable {γ : Type}
variable {h : Answers} {win : Goal (scheme caps) γ}
/-- A session of the engine, in which the relay passes all messages on. Its runs have the numbers from `o`. -/
def sessionC (o : ℕ) (t : Job pair ∅ 2) (v : Entry) : Player h win (Option Unit) := ofCoins (relaysAtC o t (layout t) ((kindOf t).last + 4) v)
end MoulinUnaided.Joined.Late.Witness
