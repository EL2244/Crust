import MoulinHelped.Live.Proof.Reach
/-! # The theorems on reaching a signature -/
open MoulinMajority MoulinMajority.Live
namespace MoulinHelped.Live.Main
theorem opens_signature : OpensSignature := opensSignature
theorem reaches_signature : ReachesSignature := reachesSignature
theorem failure_figure : FailureFigure := failureFigure
theorem can_choose : CanChoose := canChoose
theorem room_at_caps : RoomAtCaps := roomAtCaps
theorem joined : Joined := fun fit => by
  obtain ⟨G, ok, room, ch, sz, hn, -, all, nine, eight, f⟩ := room_at_caps
  refine ⟨G, ok, sz, all, eight, f, nine, fun K z m fast o₀ i => ?_⟩
  have a := reaches_signature G 0 K z m G.corrupt fast 32 0.05 (1 / 2 ^ 40) o₀ i ok room ch (Finset.card_pos.1 (by omega)) (by norm_num) (by norm_num) fit
  have b := failure_figure G sz (by omega)
  exact le_trans (by linarith) a
end MoulinHelped.Live.Main
