import Rime.BoundSessions.Proof.KeyGeneration.ShellText
import Rime.Proof.KeyGeneration.ShellCalm
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (Any CalmO calmO_bind calmO_discard calmO_elim calmO_fail calmO_forM calmO_lift calmO_map calmO_mapM calmO_mk calmO_pure calm_bind calm_call calm_each calm_map calm_pure)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.BoundSessions.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι Q : Type}

theorem calm_H (x : Point G) : CalmO Any (H (T := T) x) := calmO_lift (calm_call trivial)
theorem calm_expand (x : Key) : CalmO Any (expandA (T := T) x) := calmO_lift (calm_call trivial)
theorem calm_test (p : Prop) : CalmO Any (test (T := T) p) := by unfold test; split <;> trivial
theorem calm_need (o : Option α) : CalmO Any (need (T := T) o) := trivial
theorem calm_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, CalmO Any (f i)) : CalmO Any (all l f) := calmO_forM h
theorem calm_tries (k sid C l) : CalmO Any (pieceTries (T := T) k sid C l) := by
  induction l with
  | nil => trivial
  | cons r l ih =>
    unfold pieceTries
    refine calmO_bind (calm_H _) fun _ => ?_
    generalize PieceDist.draw _ _ = o
    refine calmO_bind (calm_need o) fun _ => ?_
    split; exacts [trivial, ih]
theorem calm_tries' (k sid C l) : CalmO Any (H (T := T) (.pieceKey k sid C) >>= fun x => pieceTries x sid C l) :=
  calmO_bind (calm_H _) fun x => calm_tries x sid C l
theorem calm_piece (k sid C) : CalmO Any (piece (T := T) k sid C) := by
  have := calm_tries' (T := T) k sid C (List.finRange 64)
  with_reducible (unfold piece; exact this)
theorem calm_keyId (k sid) (i j : Party G) : CalmO Any (keyId (T := T) k sid i j) := by
  unfold keyId
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_view (V k) (e : Party G → Entry G) : CalmO Any (view (T := T) V k e) := by
  unfold view
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_hostSign (s c m r) : CalmO Any (identitySign (T := T) s c m r) := by
  unfold identitySign
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_unbox (s c m r) : CalmO Any (unbox (T := T) s c m r) := by
  unfold unbox
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_payload (s) (i j : Party G) : CalmO Any (dealSeeds (T := T) s i j) := by
  unfold dealSeeds
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_load (P i x) : CalmO Any (load (T := T) P i x) := by
  unfold load
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_check (p r) : CalmO Any (check (T := T) p r) := by
  unfold check
  repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload ..
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_recover (p s i r) : CalmO Any (BoundSessions.recover (T := T) p s i r) :=
  calmO_bind (calm_check ..) fun _ => calmO_bind (calm_unbox ..) fun _ => calmO_bind (calm_load ..) fun _ => trivial
theorem calm_inst (p s i) (a : BoundSessions.Run G) (r) : CalmO Any (a.step (T := T) p s i r) := by
  cases a <;> cases r <;> simp only [Run.step]
  all_goals repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload .. | exact calm_load .. | apply calmO_elim
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_spill (i) (a : BoundSessions.Run G) (r) : CalmO Any (a.spill (T := T) i r) := by
  cases a <;> cases r <;> simp only [Run.spill]
  all_goals repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload .. | exact calm_load .. | apply calmO_elim
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
theorem calm_opened (p s i r) : CalmO Any (unboxed (T := T) p s i r) := calmO_bind (calm_check ..) fun _ => calm_unbox ..
theorem calm_root (z : Root G) : CalmO Any (z.value (T := T)) := by cases z <;> exact calm_H _
theorem calm_away (s) (x : Away G) : CalmO Any (x.answer (T := T) s) := by
  rcases x with _ | ⟨_ | _ | _⟩ | _ | _ | _ <;> simp only [Away.answer, Trail.value]
  all_goals repeat' first
    | (with_reducible
      first
      | exact calm_H _ | exact calm_expand _ | exact calm_test _ | exact calm_need _ | apply calm_all
      | exact calm_piece .. | exact calm_keyId .. | exact calm_view .. | exact calm_hostSign .. | exact calm_unbox .. | exact calm_payload .. | exact calm_root _
      | assumption | exact calmO_pure _ | exact calmO_fail | exact calm_pure _ | intro _ | apply calmO_bind | apply calmO_map | apply calmO_discard | apply calmO_mapM
      | apply calmO_forM | apply calmO_mk | apply calmO_lift | apply calm_bind | apply calm_map | apply calm_each)
    | split | dsimp only
end Rime.BoundSessions.Keygen.Shell
