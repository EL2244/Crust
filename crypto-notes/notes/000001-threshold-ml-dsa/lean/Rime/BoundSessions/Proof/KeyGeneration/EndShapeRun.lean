import Rime.BoundSessions.Proof.KeyGeneration.EndShapeUp
import Rime.Proof.KeyGeneration.EndShapeRun
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shape
export Rime.Keygen.Shape (Few calls_less calls_map few_discard few_else few_fail few_first few_forM few_ite few_map few_mapM few_mk few_once few_pure few_then led_nodup)
end Rime.BoundSessions.Keygen.Shape
noncomputable section
namespace Rime.BoundSessions.Keygen.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (p : Description G) (i : Party G) (m : ℕ)
theorem few_on_two (R a b c d f e) : Few reaches 1 (onRun (T := T) C' ld p i m R (.two a b c d f) (.two e)) := by
  simp only [onRun]
  repeat' first
    | with_reducible exact few_pure _ | with_reducible exact few_fail
    | (with_reducible refine few_then ?_ fun _ => ?_)
      · repeat' first
          | with_reducible first
              | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_keyId .. | exact few_hostSign ..
              | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
              | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
              | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
              | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
          | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
          | split | dsimp only
    | (with_reducible refine few_first ?_ fun _ => ?_)
      swap
      · repeat' first
          | with_reducible first
              | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_keyId .. | exact few_hostSign ..
              | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
              | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
              | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
              | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
          | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
          | split | dsimp only
    | with_reducible first
      | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | exact few_text (few_H _)
      | exact few_text (few_then (few_H _) fun _ => few_piece ..)
      | refine few_some few_quit fun _ => ?_
    | (with_reducible refine few_mk ?_); exact calls_one _
    | (with_reducible refine few_once (led_nodup _) C' (fun _ e => ?_) ?_)
      · rw [if_neg e]; exact few_text (few_then (few_H _) fun _ => few_piece ..)
    | split | dsimp only
theorem few_on_three (R a b c d f g h k l e x) : Few reaches 1 (onRun (T := T) C' ld p i m R (.three a b c d f g h k l) (.three e x)) := by
  simp only [onRun]
  repeat' first
    | with_reducible exact few_pure _ | with_reducible exact few_fail
    | (with_reducible refine few_then ?_ fun _ => ?_)
      · repeat' first
          | with_reducible first
              | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_keyId .. | exact few_hostSign ..
              | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
              | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
              | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
              | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
          | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
          | split | dsimp only
    | (with_reducible refine few_first ?_ fun _ => ?_)
      swap
      · repeat' first
          | with_reducible first
              | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_keyId .. | exact few_hostSign ..
              | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
              | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
              | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
              | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
          | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
          | split | dsimp only
    | with_reducible first
      | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | exact few_text (few_H _)
      | exact few_text (few_then (few_H _) fun _ => few_piece ..)
      | refine few_some few_quit fun _ => ?_
    | (with_reducible refine few_mk ?_); exact calls_one _
    | (with_reducible refine few_once (led_nodup _) C' (fun _ e => ?_) ?_)
      · rw [if_neg e]; exact few_text (few_then (few_H _) fun _ => few_piece ..)
    | split | dsimp only
theorem few_on_four (R a b c d f g h k l n e) : Few reaches 1 (onRun (T := T) C' ld p i m R (.four a b c d f g h k l n) (.four e)) := by
  simp only [onRun]
  repeat' first
    | with_reducible exact few_pure _ | with_reducible exact few_fail
    | (with_reducible refine few_then ?_ fun _ => ?_)
      · repeat' first
          | with_reducible first
              | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_keyId .. | exact few_hostSign ..
              | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
              | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
              | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
              | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
          | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
          | split | dsimp only
    | (with_reducible refine few_first ?_ fun _ => ?_)
      swap
      · repeat' first
          | with_reducible first
              | exact few_pure _ | exact few_fail | exact few_H _ | exact few_expand _ | exact few_test _ | exact few_piece .. | exact few_keyId .. | exact few_hostSign ..
              | exact few_view .. | exact few_check .. | exact few_recover .. | exact few_step .. | exact few_keep _ | exact few_quit
              | exact few_rest .. | refine few_text ?_ | refine few_all fun _ => ?_ | refine few_some ?_ fun _ => ?_
              | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
              | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_
          | (with_reducible refine few_mk ?_); exact calls_call _ (Nat.le_refl 0)
          | split | dsimp only
    | with_reducible first
      | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | exact few_text (few_H _)
      | exact few_text (few_then (few_H _) fun _ => few_piece ..)
      | refine few_some few_quit fun _ => ?_
    | (with_reducible refine few_mk ?_); exact calls_one _
    | (with_reducible refine few_once (led_nodup _) C' (fun _ e => ?_) ?_)
      · rw [if_neg e]; exact few_text (few_then (few_H _) fun _ => few_piece ..)
    | split | dsimp only
theorem few_onRun (R a r) : Few reaches 1 (onRun (T := T) C' ld p i m R a r) := by
  cases a <;> cases r <;> first | exact few_fail | apply few_on_two | apply few_on_three | apply few_on_four
theorem few_upStep (s : Up T) (a r) : Few reaches 1 (step C' ld p i m s a r) := by
  unfold step
  refine few_ite (fun _ => few_else ?_ few_quit) fun _ => ?_ <;> split <;> first
    | exact few_then (few_keep _) fun _ => few_then (few_replyOne ..) fun _ => few_pure _
    | exact few_map (few_onRun ..) | exact few_map ((few_replyThree ..).mono zero_le_one) | exact few_map (few_text (few_step ..))
theorem few_claim (s : Up T) (r g) : Few reaches 1 (claim s r g) := by
  unfold claim; split
  · exact few_then (few_keep _) fun _ => few_ite (fun _ => few_first (few_mk (calls_one _)) fun _ => few_pure _) fun _ => few_pure _
  · exact few_pure _
theorem few_upRecover (s : Up T) (r) : Few reaches 1 (recover p i s r) := by
  unfold recover
  refine few_then (few_text (few_check ..)) fun _ => few_first (few_claim ..) fun _ => ?_
  split; exacts [few_pure _, few_then (few_keep _) fun _ => few_map (few_text (few_recover ..))]
theorem few_spill (a : BoundSessions.Run G) (r) : Few (hashes (T := T)) 0 (a.spill i r) := by
  cases a <;> cases r <;> simp only [Run.spill] <;> repeat' first
    | exact few_pure _ | exact few_H _ | exact few_view .. | exact few_mapM fun _ => few_H _ | refine few_then ?_ fun _ => ?_
theorem few_upSpill (a r) : Few reaches 0 (spill (T := T) i m a r) := by
  unfold spill; split
  exacts [few_map (few_mapM fun _ => few_mk (calls_call _ (Nat.le_refl 0))), few_text (few_spill ..)]
theorem calls_after {α β γ : Type} {q : W T α} {q' : W T β} (h : Few reaches 1 q) (h' : Few reaches 0 q') {f : α → Option β} {g : Option α → Option β → γ} :
    Law.Calls reaches (q.run >>= fun o => g o <$> o.elim q'.run fun x => pure (f x)) 1 :=
  calls_add (m := 0) h fun | none => calls_map h' | some _ => trivial
variable {C' ld} {w : ℕ}
theorem held_calls (a : Held G) (x : Ask G T.P) : Law.Calls (fun _ => true) (a.answer (T := T) x) (1 * true.toNat) := by
  cases x; exacts [calls_one _, calls_one _, trivial, trivial]
theorem serve_calls (fit : Fit T C' ld w) (r : ℕ) (x : Call T) (s : Up T) (h : ¬ x.isOra) :
    Law.Calls forwards (serve C' ld r x s) (w + 1) ∧ Law.Calls sends (serve C' ld r x s) 1 := by
  have both {α : Type} {q : Mid T α} (u : Law.Calls reaches q 1) : Law.Calls forwards q (w + 1) ∧ Law.Calls sends q 1 :=
    ⟨Law.calls_mono (calls_less u fun x e => by simp [reaches, e]) (by omega), calls_less u fun x e => by simp [reaches, e]⟩
  cases x <;> simp only [serve]
  case ora => exact absurd rfl h
  case name => exact ⟨trivial, trivial⟩
  case request n l x =>
    split
    · rename_i g a _
      have u := calls_via (c' := fun _ => true) (fit.work g a.toShare (room s.log g.gid) x (s.links (n, l))).1 (held_calls a)
      exact ⟨calls_map (Law.calls_mono (calls_via (k := 1) u fun z => calls_one _) (by omega)),
        calls_map (Law.calls_mono (calls_via (k := 0) u fun z => calls_call _ (Nat.le_refl 0)) (by omega))⟩
    · exact both (calls_map (calls_one _))
    · exact ⟨trivial, trivial⟩
  all_goals
    refine both ?_
    repeat' first
      | exact calls_pure _ | exact calls_after (few_upStep ..) (few_upSpill ..)
      | exact calls_after (few_upRecover ..) (few_text (few_then (few_check ..) fun _ => few_unbox ..))
      | exact calls_map ((few_start ..).mono zero_le_one) | exact calls_map (few_text (few_away ..)) | split
end Rime.BoundSessions.Keygen.Shape
