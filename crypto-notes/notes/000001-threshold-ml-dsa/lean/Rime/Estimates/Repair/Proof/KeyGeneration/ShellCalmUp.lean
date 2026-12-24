import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCalm
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α : Type} (C' : PieceSet G) (ld : Party G)
@[reducible] def Still : Op T → Prop | .make .. | .request .. => False | _ => True
theorem calmO_foldlM {β ι : Type} {Q : Type} {R : Q → Type} {ok : Q → Prop} {l : List ι} {f : β → ι → OptionT (Prog Q R) β}
    (h : ∀ b i, CalmO ok (f b i)) (b : β) : CalmO ok (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact calmO_pure _
  | cons a l ih => rw [List.foldlM_cons]; exact calmO_bind (h b a) ih
theorem calm_route (i m) (z : Ora T) : Calm Still (route i m z) := by
  unfold route; split <;> first | exact calm_map _ (calm_call trivial) | exact calm_call trivial
theorem calm_text {i m} {p : Y T α} (h : CalmO Any p) : CalmO Still (text i m p) := calm_via h.noDraw (calm_route i m)
theorem calm_quit : CalmO Still (quit : W T α) := calm_map _ (calm_call trivial)
theorem calm_keep (p : Prop) : CalmO Still (keep (T := T) p) := by unfold keep; split; exacts [trivial, calm_quit]
theorem calm_restOf (i m j) : CalmO Still (restOf (T := T) C' i m j) :=
  calmO_mapM fun _ => by split; exacts [trivial, calm_text (calm_H _)]
theorem calm_found (i m s V e) : CalmO Still (Keygen.found (T := T) i m s V e) := by
  unfold Keygen.found
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_third .. | exact calm_check .. | exact calm_claim .. | exact calm_meets ..
      | exact calmO_lift (calm_via (calm_install ..).noDraw (calm_route _ _)) | exact calmO_mk (calm_pure _) | apply calmO_foldlM
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_replyOne (p i m s x e) : CalmO Still (replyOne (T := T) p i m s x e) := by
  unfold replyOne
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_found ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_replyThree (p i m V e rho sid k x e' y) : CalmO Still (replyThree (T := T) p i m V e rho sid k x e' y) := by
  unfold replyThree
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_third .. | exact calm_check .. | exact calm_claim .. | exact calm_meets ..
      | exact calmO_lift (calm_via (calm_install ..).noDraw (calm_route _ _)) | exact calmO_mk (calm_pure _) | apply calmO_foldlM
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_third (i m V e sid A R) : CalmO Still (third (T := T) C' ld i m V e sid A R) := by
  unfold third
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_check .. | exact calm_claim .. | exact calm_meets ..
      | exact calmO_lift (calm_via (calm_install ..).noDraw (calm_route _ _)) | exact calmO_mk (calm_pure _)
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_onRun (p i m R a r) : CalmO Still (onRun (T := T) C' ld p i m R a r) := by
  cases a <;> cases r <;> simp only [onRun]
  all_goals repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_third .. | exact calm_check .. | exact calm_claim .. | exact calm_meets ..
      | exact calmO_lift (calm_via (calm_install ..).noDraw (calm_route _ _)) | exact calmO_mk (calm_pure _) | apply calmO_foldlM
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_step (p i m s a r) : CalmO Still (Keygen.step (T := T) C' ld p i m s a r) := by
  unfold Keygen.step
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_replyOne .. | exact calm_replyThree .. | exact calm_onRun ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_claim (s r x) : CalmO Still (claim (T := T) s r x) := by
  unfold claim
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_third .. | exact calm_check .. | exact calm_claim .. | exact calm_meets ..
      | exact calmO_lift (calm_via (calm_install ..).noDraw (calm_route _ _)) | exact calmO_mk (calm_pure _) | apply calmO_foldlM
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_upRecover (p i s r) : CalmO Still (Keygen.recover (T := T) p i s r) := by
  unfold Keygen.recover
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_check .. | exact calm_claim .. | exact calm_recover ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_meets (i s P x) : CalmO Still (meets (T := T) i s P x) := by
  unfold meets
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_check .. | exact calm_claim .. | exact calm_meets ..
      | exact calmO_lift (calm_via (calm_install ..).noDraw (calm_route _ _)) | exact calmO_mk (calm_pure _)
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_upAdopt (p i s r l) : CalmO Still (Keygen.adopt (T := T) p i s r l) := by
  unfold Keygen.adopt
  repeat' first
    | (with_reducible
      first
      | exact calm_keep _ | exact calm_quit | exact calm_restOf .. | apply calm_text | apply calmO_else | apply calmO_elim
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_seedId .. | exact calm_tries .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | exact calm_inst .. | exact calm_check .. | exact calm_claim .. | exact calm_meets ..
      | exact calmO_lift (calm_via (calm_install ..).noDraw (calm_route _ _)) | exact calmO_mk (calm_pure _)
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem calm_upSpill (i m) (a : Repair.Run G) (r) : CalmO Still (Keygen.spill (T := T) i m a r) := by
  unfold Keygen.spill; split
  · exact calmO_map _ (calmO_mapM fun _ => calmO_mk (calm_call trivial))
  · exact calm_text (calm_spill ..)
theorem calm_serve (r) (x : Call T) (s) (h : ¬ x matches .start _ | .request ..) : Calm Still (Keygen.serve C' ld r x s) := by
  cases x <;> simp only [Keygen.serve]
  case ora => exact calm_map _ (calm_call trivial)
  case name => trivial
  case start => simp at h
  case request => simp at h
  case step =>
    split
    · exact calm_bind (calm_step ..) fun o => calm_map _ (by cases o; exacts [calm_upSpill .., calm_pure _])
    · trivial
  case recover =>
    split; split
    · exact calm_bind (calm_upRecover ..) fun o => calm_map _ (by cases o; exacts [calm_text (calm_opened ..), calm_pure _])
    · trivial
    · trivial
  case away => split; exacts [calm_map _ (calm_text (calm_away ..)), trivial]
  case spare => trivial
  case adopt =>
    split
    · split_ifs
      · exact calm_map _ (calm_upAdopt ..)
      · trivial
    · trivial

theorem low_up {p : Low T α} (h : Calm Any p) : CalmO Any (up p) := calmO_lift h
theorem low_base (z : Ora T) : Calm Any (base z) := calm_call trivial
theorem low_cell (z : Cell G) : Calm Any (cell (T := T) z) := calm_call trivial
theorem low_must (p : Prop) : CalmO Any (must (T := T) p) := by unfold must; split <;> trivial
theorem low_got (p : Option α) : CalmO Any (got (T := T) p) := trivial
theorem low_draw (b : Box' T) (m V x) : CalmO Any (drawOf 0 b m V x) := by
  simp only [drawOf, Nat.reduceLeDiff, if_false]
  repeat' first
    | (with_reducible
      first
      | exact low_base _ | exact low_cell _ | exact low_must _ | exact low_got _ | apply low_up
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem low_deal (b : Box' T) (m x) : CalmO Any (dealOf 0 b m x) := by
  simp only [dealOf, Nat.reduceLeDiff, if_false]
  repeat' first
    | (with_reducible
      first
      | exact low_base _ | exact low_cell _ | exact low_must _ | exact low_got _ | apply low_up
      | exact low_draw ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem low_star (b : Box' T) (a) : CalmO Any (starOf b a) := by
  simp only [starOf]
  repeat' first
    | (with_reducible
      first
      | exact low_base _ | exact low_cell _ | exact low_must _ | exact low_got _ | apply low_up
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem low_pair (b : Box' T) (a j V i) : CalmO Any (pairOf 0 b a j V i) := by
  simp only [pairOf, Nat.reduceLeDiff, if_false]
  repeat' first
    | (with_reducible
      first
      | exact low_base _ | exact low_cell _ | exact low_must _ | exact low_got _ | apply low_up
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
attribute [local irreducible] gaussianSample
theorem low_tries (k sid l u) : CalmO Any (triesOf (T := T) C' k sid l u) := by
  induction l generalizing u with
  | nil => trivial
  | cons r l ih =>
    refine calmO_bind (low_up (low_base (.h (.piece sid C' r)))) fun lab => calmO_bind (low_must (lab ∉ u)) fun _ => ?_
    generalize PieceDist.draw _ _ = o
    cases o
    · exact calmO_pure _
    · dsimp only; split; exacts [calmO_pure _, ih _]
theorem low_plain (st : Stem G) (x) : Calm Any (Stem.plain (T := T) st x) := by cases st <;> exact low_base _
theorem low_seeds (b : Box' T) (l m rest) : CalmO Any (seedsOf (T := T) C' 0 b l m rest) :=
  calmO_mapM fun _ => by split; exacts [low_deal .., calmO_pure _]
theorem low_hid (b : Box' T) (st m rest) : CalmO Any (hidAt (T := T) C' 0 b st m rest) := by
  rw [hidAt_zero]; exact calmO_bind (low_seeds ..) fun _ => low_up (low_plain ..)
theorem low_keyOf (b : Box' T) (a j) : CalmO Any (keyOf (T := T) C' 0 b a j) :=
  calmO_bind (low_got _) fun _ => calmO_bind (low_got _) fun _ => low_hid ..
theorem low_serves (b : Box' T) (i k x) : Calm Any (serves C' 0 b i k x) := by
  cases x <;> simp only [serves, ownF, bothF, Nat.reduceLeDiff, if_false]
  case h | f => exact low_base _
  case' own => refine calm_map _ (show CalmO Any _ from ?_)
  case' pair => split <;> [refine calm_map _ (show CalmO Any _ from ?_); exact calm_pure _]
  all_goals repeat' with_reducible first
    | exact low_base _ | exact low_must _ | exact low_got _ | apply low_up | exact low_deal .. | exact low_star ..
    | exact low_pair .. | exact low_keyOf .. | intro _ | apply calmO_bind | apply calmO_map
theorem low_act (b : Box' T) (x : Op T) (h : Still x) : CalmO Any (act C' ld 0 b x) := by
  cases x <;> first | exact h.elim | skip
  all_goals simp only [act, Keygen.hash, kemOf, coinOf, siOf, leadOf, settled, ownF, bothF, read_zero, ask_zero,
    Nat.reduceLeDiff, if_false]
  all_goals repeat' first
    | (with_reducible
      first
      | exact low_base _ | exact low_cell _ | exact low_must _ | exact low_got _ | apply low_up
      | exact low_draw .. | exact low_deal .. | exact low_star .. | exact low_pair .. | exact low_tries .. | exact low_seeds .. | exact low_hid .. | exact low_keyOf ..
      | exact calm_via (noise_noDraw _ _ _) (low_serves C' _ _ _)
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | ((with_reducible apply calmO_mk); exact ⟨trivial, fun _ => trivial⟩) | split | dsimp only
theorem low_answer (x : Op T) (b : Box' T) (h : Still x) : NoDraw (answer C' ld 0 x b) := by
  have r : NoDraw (refuse C' ld 0 b x) := by
    unfold refuse; split; exacts [trivial, noDraw_map _ (low_act C' ld b x h).noDraw]
  cases x <;> first | exact r | (simp only [answer, ask_zero]; exact noDraw_map _ (low_base _).noDraw)
theorem noDraw_upper {p : Mid T α} (h : Calm Still p) (b : Box' T) : NoDraw (p.serve (answer C' ld 0) b) := h.serve (low_answer C' ld) b
theorem noDraw_right (r) (x : Call T) (t : Right T) (h : ¬ x matches .start _ | .request ..) : NoDraw (right C' ld r x t) :=
  noDraw_map _ (noDraw_upper C' ld (calm_serve C' ld r x t.1 h) _)
end Rime.Estimates.Repair.Still.Keygen.Shell
