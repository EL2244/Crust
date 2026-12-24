import MoulinMajority.Live.Hints.Proof.Crossing
import MoulinMajority.Live.Hints.Proof.Top
import MoulinMajority.Live.Main
/-! # The theorems on reaching a signature with no computed premise -/
namespace MoulinMajority.Live.Hints.Main
theorem one_chance : OneChance := oneChance_of crossing
theorem opens_signature : Opens := opens_of_chance one_chance
theorem reaches_signature : Reaches := reaches_of_chance one_chance
theorem failure_figure : Figure := figure
theorem reaches_at_caps : AtCaps := atCaps_of_chance one_chance
theorem reaches_with : ReachesWith := reachesWith
theorem room_for_many : RoomForMany := roomForMany
theorem opens_at_caps : OpensAtCaps := by
  obtain ⟨G, ok, room, ch, sz, hn, all, t, eight⟩ := room_for_many
  refine ⟨G, ok, sz, all, t, eight, fun K big z m o₀ => ?_⟩
  have a := opens_signature G 0 K z m G.corrupt (2 ^ 20) (2 ^ 10) o₀ ok (room _ (by norm_num)) ch (Finset.card_pos.1 (by omega)) big
  exact le_trans (sub_le_sub_left (failure_figure G sz (by omega)) 1) a
theorem from_hints : FromHints := fun _ _ h =>
  (Common.mean_mono _ fun A _ => Common.mean_mono _ fun k _ => Common.ind_mono fun ⟨p, n⟩ => ⟨p, fun f => n fun G past rho i ok r ps =>
    (Live.Main.one_attempt G past rho A k i ok r ps).trans (add_le_add le_rfl (f G past rho i ok))⟩).trans h
end MoulinMajority.Live.Hints.Main
