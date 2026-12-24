-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.FamReply`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamQ
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpQWire
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset

theorem Stop.replyBlindP (keeps : Keeps) : Stop.ReplyBlindP := Stop.replyBlindP_final keeps
theorem Stop.replyFirstP (keeps : Keeps) : Stop.ReplyFirstP := Stop.replyFirstP_of keeps
theorem Stop.replyBlindQ (keeps : Keeps) : Stop.ReplyBlindQ :=
  Stop.replyBlindQ_help keeps Stop.blindFlyQ_help (Stop.blindDoneQ_of Stop.blindDone_help)
theorem Stop.replyFirstQ (keeps : Keeps) : Stop.ReplyFirstQ := Stop.replyFirstQ_of keeps
theorem Stop.repliesP (keeps : Keeps) : Stop.RepliesP :=
  Stop.repliesP_of keeps (Stop.replyBlindP keeps) (Stop.replyFirstP keeps)
theorem Stop.repliesQ (keeps : Keeps) : Stop.RepliesQ :=
  Stop.repliesQ_of keeps (Stop.replyBlindQ keeps) (Stop.replyFirstQ keeps)
theorem Stop.stepsP (keeps : Keeps) : Stop.StepsP := Stop.stepsP_of keeps (Stop.repliesP keeps)
theorem Stop.stepsQ (keeps : Keeps) : Stop.StepsQ := Stop.stepsQ_of keeps (Stop.repliesQ keeps)
end MoulinMajority.Adaptive
