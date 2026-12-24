import MoulinMajority.Live.Hints.Main
import MoulinHelped.Live.Hints.Proof.Reach
/-! # The theorems on reaching a signature with no computed premise -/
namespace MoulinHelped.Live.Hints.Main
theorem one_chance : OneChance := oneChance_of MoulinMajority.Live.Hints.Main.one_chance
theorem opens_signature : Opens := opens_of_chance one_chance
theorem reaches_signature : Reaches := reaches_of_chance one_chance
theorem failure_figure : Figure := figure
theorem reaches_at_caps : AtCaps := atCaps_of_chance one_chance
theorem reaches_with : ReachesWith := reachesWith
theorem room_for_many : RoomForMany := roomForMany
theorem opens_at_caps : OpensAtCaps := by
  obtain ⟨G, ok, room, ch, sz, hn, all, t, f, eight⟩ := room_for_many
  refine ⟨G, ok, sz, all, t, f, eight, fun K big z m fast o₀ => ?_⟩
  have a := opens_signature G 0 K z m G.corrupt fast (2 ^ 20) (2 ^ 10) o₀ ok (room _ (by norm_num)) ch (Finset.card_pos.1 (by omega)) big
  exact le_trans (sub_le_sub_left (failure_figure G sz (by omega)) 1) a
end MoulinHelped.Live.Hints.Main
