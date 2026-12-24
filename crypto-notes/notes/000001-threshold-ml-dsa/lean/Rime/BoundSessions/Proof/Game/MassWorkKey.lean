import Rime.BoundSessions.Proof.Game.MassWorkBase
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
theorem len_dealers (j : Party (setting ρ W)) : (dealers j).length ≤ (setting ρ W).width := len_filter (len_below j)
theorem cost_sign (c m rnd) : Cost 1 (identitySign (W := W) seed c m rnd) := Cost.bind (cost_H _) fun _ => cost_need _
theorem cost_round1 : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round1 p seed i) := by
  unfold round1
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_dealers _ | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_one (a b c e) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.one a b c) (.one e)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_dealers _ | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_two (a b c d f e) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.two a b c d f) (.two e)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_dealers _ | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_three (a b c d f g h k l e q) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.three a b c d f g h k l) (.three e q)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_dealers _ | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_four (a b c d f g h k l m e) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i (.four a b c d f g h k l m) (.four e)) := by
  simp only [round]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_sign .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _) | exact len_dealers _ | exact len_zip (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le (setting ρ W).width]
theorem cost_round (a r) : Cost (200 * ((setting ρ W).width + 1) ^ 2) (round x p seed i a r) := by
  cases a <;> cases r <;>
    first | exact Cost.fail | exact cost_one .. | exact cost_two .. | exact cost_three .. | exact cost_four ..
end Rime.BoundSessions.Model
