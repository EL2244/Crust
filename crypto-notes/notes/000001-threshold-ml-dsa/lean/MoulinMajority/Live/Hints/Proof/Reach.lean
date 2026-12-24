import MoulinMajority.Live.Hints.Proof.FewEmpty
import MoulinMajority.Live.Hints.Proof.LinkedMost
import MoulinMajority.Live.Hints.Proof.ReachOf
import MoulinMajority.Live.Hints.Proof.VoidFew
/-! # The game side, for each proved bound on the failure of an attempt -/
namespace MoulinMajority.Live.Hints
theorem opensWith : OpensWith := opensWith_of fewEmpty completesFew linkedMost
theorem reachesWith : ReachesWith := reachesWith_of opensWith
end MoulinMajority.Live.Hints
