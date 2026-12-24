import Rime.OpenForm.Proof.Plan
import Rime.Proof.Game.MassWork
import Rime.Proof.OpenSessions.Work
/-! # The calls of the hashes that one move makes -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Shared.Games Shared.GamesRime Common Common.Hop Rime.Model Rime.Keygen
section
variable {G : Setting} {T : Signer G} (p : Description G) (seed : Key) (i : Party G) (x : Bool)
theorem cost_signAs (c m rnd) : Cost 1 (signAs (T := T) seed c m rnd) := Cost.bind (cost_H _) fun _ => cost_need _
theorem cost_ids (sid) {γ : Type} (out : List (γ × Dig × Dig)) : Cost (G.width * 2) (pairIds (T := T) i sid out) :=
  Cost.ite (m := 0) (Cost.mapM (len_zip (len_above _)) fun _ => .bind (cost_H _) fun _ => cost_keyId ..) (.pure0 _)
theorem cost_keys (ps) : Cost (G.width * 1) (pairKeys (T := T) i ps) :=
  Cost.ite (n := G.width * 1) (m := 0) (Cost.mapM (len_others _) fun j => cost_H (.pairKey (ps j))) (.pure0 _)
theorem cost_start : Cost (200 * (G.width + 1) ^ 2) (Rime.start (T := T) p seed i) := by
  unfold Rime.start
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_signAs .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_ids .. | exact cost_keys ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le G.width]
theorem cost_one (a b c e) : Cost (200 * (G.width + 1) ^ 2) (roundZ (T := T) p seed i x (.one a b c) (.one e)) := by
  simp only [roundZ]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_signAs .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_ids .. | exact cost_keys ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le G.width]
theorem cost_two (a b c d f e) : Cost (200 * (G.width + 1) ^ 2) (roundZ (T := T) p seed i x (.two a b c d f) (.two e)) := by
  simp only [roundZ]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_signAs .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_ids .. | exact cost_keys ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le G.width]
theorem cost_three (a b c d f g h k l e q) :
    Cost (200 * (G.width + 1) ^ 2) (roundZ (T := T) p seed i x (.three a b c d f g h k l) (.three e q)) := by
  simp only [roundZ]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_signAs .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_ids .. | exact cost_keys ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le G.width]
theorem cost_four (a b c d f g h k l m e) :
    Cost (200 * (G.width + 1) ^ 2) (roundZ (T := T) p seed i x (.four a b c d f g h k l m) (.four e)) := by
  simp only [roundZ]
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_piece .. | exact cost_keyId .. | exact cost_payload .. | exact cost_view ..
      | exact cost_signAs .. | exact cost_load .. | exact cost_unbox .. | exact cost_sample _ | exact cost_ids .. | exact cost_keys ..
      | exact len_parties | exact len_above _ | exact len_below _ | exact len_others _ | exact len_led _ | exact len_held _
      | exact len_filter (len_above _)
      | apply Cost.bind | apply Cost.ite | apply Cost.mapM | apply Cost.all | apply Cost.discard | apply Cost.map | apply Cost.elim
      | intro _
    | split | dsimp only
  nlinarith [Nat.zero_le G.width]
theorem cost_roundZ (a r) : Cost (200 * (G.width + 1) ^ 2) (roundZ (T := T) p seed i x a r) := by
  cases a <;> cases r <;>
    first | exact Cost.fail | exact cost_one .. | exact cost_two .. | exact cost_three .. | exact cost_four ..
end
open Rime.Open (setting signer)
variable {ℓ : Line} {W : World ℓ.n}
theorem spent_held {α : Type} {n : ℕ} (a : Held (setting ℓ W)) {p : Open.Z ℓ W α} (h : Spent n p) :
    Spent n (p.via (a.answer (T := signer ℓ W))) :=
  Law.calls_mono (calls_via (k := 1) h fun | .h _ | .f _ => calls_one _ | .own _ | .pair .. => trivial) (by omega)
theorem work_setup : Spent (work (setting ℓ W) (Sess.work ℓ)) (setup (W := W)) := by
  have n : ℓ.n ≤ (setting ℓ W).width := Nat.le_add_right ..
  have big : 200 * ((setting ℓ W).width + 1) ≤ 200 * ((setting ℓ W).width + 1) ^ 2 := by nlinarith
  unfold work
  refine Spent.mono (Spent.bind (spent_sample _) fun _ => .bind (.each fun _ => .ite (cost_H _) (.pure0 _)) fun _ => .pure0 _) ?_
  omega
theorem work_answer (x y s) : Spent (work (setting ℓ W) (Sess.work ℓ)) (answer (W := W) x y s) := by
  have big : 200 * ((setting ℓ W).width + 1) ≤ 200 * ((setting ℓ W).width + 1) ^ 2 := by nlinarith
  unfold work
  cases y <;> simp only [answer] <;> (try split) <;> (try split) <;> (try exact trivial)
  · exact Spent.mono (Spent.bind (cost_start ..) fun _ => .pure0 _) (by omega)
  · exact Spent.mono (Spent.bind (cost_roundZ ..) fun _ => .pure0 _) (by omega)
  · exact Spent.mono (Spent.bind (cost_recover ..) fun _ => .pure0 _) (by omega)
  · exact Spent.mono (Spent.bind (spent_sample _) fun _ => .map (cost_signAs ..)) (by omega)
  · exact Spent.mono (Spent.map (spent_held _ (Spent.map (Sess.works ℓ W ..)))) (by omega)
theorem work_final (k least c f s) : Spent (work (setting ℓ W) (Sess.work ℓ)) (final (W := W) k least c f s) := by
  have big : 200 * ((setting ℓ W).width + 1) ≤ 200 * ((setting ℓ W).width + 1) ^ 2 := by nlinarith
  unfold work final verdict
  refine Spent.mono (Spent.elim (.pure0 _) fun _ => .bind (cost_check ..) fun _ => .elim (.pure0 _) fun _ => .map
    (.bind (n := 7) (Core.calls_pointOf (fun _ => calls_one _) ..) fun _ =>
      .bind (n := 7) (Core.calls_pointOf (fun _ => calls_one _) ..) fun _ => .pure0 _)) ?_
  omega
end Rime.Tie.OpenTie.Outer
