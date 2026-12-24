import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTac
import Rime.Estimates.Repair.Proof.Still
import Rime.Estimates.Repair.Proof.Via
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shape
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α ι : Type}
def hashes : Ora T → Bool | .s _ | .f _ => true | _ => false
theorem few_H (x : Point G) : Few (hashes (T := T)) 0 (H x) := few_lift (calls_call _ le_rfl)
theorem few_expand (x : Key) : Few (hashes (T := T)) 0 (expandA x) := few_lift (calls_call _ le_rfl)
theorem few_test (p : Prop) : Few (hashes (T := T)) 0 (test p) := few_ite (fun _ => few_pure _) fun _ => few_fail
theorem few_need (o : Option α) : Few (hashes (T := T)) 0 (need o) := trivial
theorem few_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, Few hashes 0 (f i)) : Few hashes 0 (all l f) := few_forM h
theorem few_tries (key sid) (C : PieceSet G) (l) : Few (hashes (T := T)) 0 (pieceTries key sid C l) := by
  induction l with
  | nil => exact few_fail
  | cons r l ih =>
    unfold pieceTries
    with_reducible refine few_then (few_H _) fun _ => ?_
    with_reducible refine few_then (few_need _) fun _ => ?_
    exact few_ite (fun _ => few_pure _) fun _ => ih
theorem few_piece (seed sid) (C : PieceSet G) : Few (hashes (T := T)) 0 (piece seed sid C) := few_then (few_H _) fun _ => few_tries ..
theorem few_seedId (seed sid) (C : PieceSet G) : Few (hashes (T := T)) 0 (seedId seed sid C) := few_map (few_H _)
theorem few_label {x : T.P} (f : T.A x → α) : Few (hashes (T := T)) 1 (OptionT.lift (f <$> call (Ora.s x)) : Y T α) :=
  few_lift (calls_map (calls_one _))
theorem few_load (P : Public G) (i x) : Few (hashes (T := T)) 1 (load P i x) := by
  unfold load; simp only [noise_answer]
  repeat' first
    | with_reducible refine few_first (few_label _) fun _ => ?_
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _ | exact few_piece .. | exact few_seedId ..
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_check (p : Description G) (r) : Few (hashes (T := T)) 0 (check p r) := by
  unfold check
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_unbox (seed gid i b) : Few (hashes (T := T)) 0 (unbox (G := G) seed gid i b) := by
  unfold unbox
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_recover (p : Description G) (seed i r) : Few (hashes (T := T)) 1 (recover p seed i r) := by
  unfold recover
  repeat' first
    | with_reducible refine few_first (few_load ..) fun _ => ?_
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _ | exact few_check .. | exact few_unbox .. | exact few_load ..
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_hostSign (seed c m rnd) : Few (hashes (T := T)) 0 (identitySign (G := G) seed c m rnd) := by
  unfold identitySign
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_payload (rs) (i j : Party G) : Few (hashes (T := T)) 0 (dealSeeds rs i j) := few_mapM fun _ => few_H _
theorem few_view (V k) (es : Party G → Entry G) : Few (hashes (T := T)) 0 (view V k es) :=
  few_then (few_mapM fun _ => few_H _) fun _ => few_H _
theorem few_elim {β : Type} {o : Option α} {p : Y T β} {f : α → Y T β} (h : Few hashes 0 p) (h' : ∀ a, Few hashes 0 (f a)) :
    Few hashes 0 (o.elim p f) := by cases o; exacts [h, h' _]
theorem few_one (p : Description G) (seed i a b c e) : Few (hashes (T := T)) 0 (Run.step p seed i (.one a b c) (.one e)) := by
  simp only [Run.step]
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _ | exact few_piece .. | exact few_seedId ..
      | exact few_load .. | exact few_unbox .. | exact few_hostSign .. | exact few_payload .. | exact few_view ..
      | refine few_elim ?_ fun _ => ?_
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_two (p : Description G) (seed i a b c d f e) : Few (hashes (T := T)) 0 (Run.step p seed i (.two a b c d f) (.two e)) := by
  simp only [Run.step]
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _ | exact few_piece .. | exact few_seedId ..
      | exact few_load .. | exact few_unbox .. | exact few_hostSign .. | exact few_payload .. | exact few_view ..
      | refine few_elim ?_ fun _ => ?_
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_three (p : Description G) (seed i a b c d f g h k l e x) : Few (hashes (T := T)) 0 (Run.step p seed i (.three a b c d f g h k l) (.three e x)) := by
  simp only [Run.step]
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _ | exact few_piece .. | exact few_seedId ..
      | exact few_load .. | exact few_unbox .. | exact few_hostSign .. | exact few_payload .. | exact few_view ..
      | refine few_elim ?_ fun _ => ?_
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_four (p : Description G) (seed i a b c d f g h k l n e) : Few (hashes (T := T)) 1 (Run.step p seed i (.four a b c d f g h k l n) (.four e)) := by
  simp only [Run.step]
  repeat' first
    | with_reducible refine few_first (few_discard (few_load ..)) fun _ => ?_
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _ | exact few_piece .. | exact few_seedId ..
      | exact few_load .. | exact few_unbox .. | exact few_hostSign .. | exact few_payload .. | exact few_view ..
      | refine few_elim ?_ fun _ => ?_
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_step (p : Description G) (seed i a r) : Few (hashes (T := T)) 1 (Run.step p seed i a r) := by
  cases a <;> cases r <;> first
    | exact few_fail | exact (few_one ..).mono zero_le_one | exact (few_two ..).mono zero_le_one
    | exact (few_three ..).mono zero_le_one | apply few_four
theorem few_root (z : Root G) : Few (hashes (T := T)) 0 z.value := by cases z <;> exact few_H _
theorem few_trail (z : Trail G) : Few (hashes (T := T)) 0 z.value := by
  cases z; exacts [few_root _, few_then (few_root _) fun _ => few_H _, few_then (few_H _) fun _ => few_H _]
theorem few_away (seed) (x : Away G) : Few (hashes (T := T)) 0 (x.answer seed) := by
  cases x <;> simp only [Away.answer] <;>
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_need _ | exact few_root _ | exact few_trail _ | exact few_hostSign ..
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine few_all fun _ => ?_
    | split | dsimp only
theorem few_tested (P : Public G) (l) : Few (hashes (T := T)) 0 (tested P l) :=
  few_mapM fun _ => few_then (few_seedId ..) fun _ => few_pure _
theorem calls_install (q : Party G) (P : Public G) (l) : Law.Calls (hashes (T := T)) (install q P l) 1 := by
  unfold install
  refine Law.calls_mono (calls_add (n := 0) (m := 1) (few_tested P l) fun o => ?_) (by omega)
  dsimp only
  split
  · exact calls_map (few_load ..)
  · exact calls_pure _
end Rime.Estimates.Repair.Still.Keygen.Shape
