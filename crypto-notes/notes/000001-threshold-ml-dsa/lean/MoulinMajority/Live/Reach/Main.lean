import MoulinMajority.Live.Proof.Reach
/-! # The theorems on reaching a signature -/
namespace MoulinMajority.Live.Main
theorem opens_signature : OpensSignature := opensSignature
theorem reaches_signature : ReachesSignature := reachesSignature
theorem failure_figure : FailureFigure := failureFigure
theorem can_choose : CanChoose := canChoose
theorem room_at_caps : RoomAtCaps := roomAtCaps
theorem reaches_at_caps : ReachesAtCaps := reachesAtCaps
end MoulinMajority.Live.Main
