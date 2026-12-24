import Rime.Estimates.Model.Functions
import Rime.Estimates.Repair.Proof.Via
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Recorded
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type}
def isF : Ora T → Bool | .f _ => true | _ => false
def Dry (p : Y T α) : Prop := Law.Calls isF p.run 0
theorem dry_pure (a : α) : Dry (pure a : Y T α) := trivial
theorem dry_failure : Dry (failure : Y T α) := trivial
theorem dry_bind {p : Y T α} {f : α → Y T β} (h : Dry p) (h' : ∀ a, Dry (f a)) : Dry (p >>= f) := calls_optionBind (n := 0) (m := 0) h h'
theorem dry_map {p : Y T α} (f : α → β) (h : Dry p) : Dry (f <$> p) := calls_optionBind (n := 0) (m := 0) h fun _ => trivial
theorem dry_discard {p : Y T α} (h : Dry p) : Dry (discard p) := dry_map _ h
theorem dry_H (x : Point G) : Dry (H (T := T) x) := ⟨le_rfl, fun _ => trivial⟩
theorem dry_expand (x : Key) : Dry (expandA (T := T) x) := ⟨le_rfl, fun _ => trivial⟩
theorem dry_draw (p : PMF α) : Dry (OptionT.lift (sample p) : Y T α) := fun _ _ => trivial
theorem dry_test (p : Prop) : Dry (test (T := T) p) := by unfold test; split_ifs <;> trivial
theorem dry_need (o : Option α) : Dry (need (T := T) o) := trivial
theorem dry_ite {p p' : Y T α} {b : Prop} {d : Decidable b} (h : Dry p) (h' : Dry p') : Dry (@ite _ b d p p') := by
  split_ifs <;> assumption
theorem dry_elim {o : Option ι} {p : Y T α} {f : ι → Y T α} (h : Dry p) (h' : ∀ a, Dry (f a)) : Dry (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem dry_mapM {l : List ι} {f : ι → Y T α} (h : ∀ i, Dry (f i)) : Dry (l.mapM f) :=
  Law.calls_mono (calls_optionMapM (n := 0) fun i _ => h i) (by simp)
theorem dry_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, Dry (f i)) : Dry (all l f) :=
  Law.calls_mono (calls_optionForM (n := 0) fun i _ => h i) (by simp)
attribute [local irreducible] gaussianSample keyCheck
theorem dry_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : Dry (pieceTries (T := T) key sid C l) := by
  induction l with
  | nil => rw [pieceTries]; exact dry_failure
  | cons r l ih =>
    rw [pieceTries]
    repeat' first
      | with_reducible first
        | exact ih
        | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
        | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
      | intro _ | dsimp only | split
theorem dry_piece (x : Key) (sid : Dig) (C : PieceSet G) : Dry (piece (T := T) x sid C) := dry_bind (dry_H _) fun _ => dry_tries ..
theorem dry_seedId (x : Key) (sid : Dig) (C : PieceSet G) : Dry (seedId (T := T) x sid C) := dry_map _ (dry_H _)
theorem dry_noise (x : T.P) (label : T.A x → Dig) (i : Party G) (a : Held G) :
    Dry (OptionT.lift ((noise x label i).via a.answer) : Y T _) := by
  rw [noise_answer]; exact ⟨le_rfl, fun _ => trivial⟩
theorem dry_load (P : Public G) (i : Party G) (x : List Key) : Dry (load (T := T) P i x) := by
  unfold load
  repeat' first
    | with_reducible first
      | exact dry_piece .. | exact dry_seedId .. | exact dry_noise ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_check (p : Description G) (r : RecoveryData G) : Dry (check (T := T) p r) := by
  unfold check
  repeat' first
    | with_reducible first
      | exact dry_pure _
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_unbox (x : Key) (gid : Dig) (i : ℕ) (b : Box) : Dry (unbox (T := T) x gid i b) := by
  unfold unbox
  repeat' first
    | with_reducible first
      | exact dry_pure _
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_recover (p : Description G) (x : Key) (i : Party G) (r : RecoveryData G) : Dry (recover (T := T) p x i r) := by
  unfold recover
  repeat' first
    | with_reducible first
      | exact dry_check .. | exact dry_load .. | exact dry_unbox ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_hostSign (x : Key) (c : String) (m : Dig) (r : Key) : Dry (identitySign (T := T) x c m r) := by
  unfold identitySign
  repeat' first
    | with_reducible first
      | exact dry_pure _
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_payload (rs : Dig) (i j : Party G) : Dry (dealSeeds (T := T) rs i j) := dry_mapM fun _ => dry_H _
theorem dry_view (V : Dig) (k : ℕ) (e : Party G → Entry G) : Dry (view (T := T) V k e) := by
  unfold view
  repeat' first
    | with_reducible first
      | exact dry_pure _
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_start (p : Description G) (x : Key) (i : Party G) : Dry (start (T := T) p x i) := by
  unfold start
  repeat' first
    | with_reducible first
      | exact dry_payload ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_step (p : Description G) (x : Key) (i : Party G) (a : Run G) (r : Reply G) : Dry (a.step (T := T) p x i r) := by
  cases a <;> cases r <;> rw [Run.step]
  repeat' first
    | with_reducible first
      | exact dry_payload .. | exact dry_view .. | exact dry_hostSign .. | exact dry_seedId .. | exact dry_piece .. | exact dry_load .. | exact dry_unbox ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
  all_goals simp_all
theorem dry_spill (i : Party G) (a : Run G) (r : Reply G) : Dry (a.spill (T := T) i r) := by
  cases a <;> cases r <;> unfold Run.spill
  repeat' first
    | with_reducible first
      | exact dry_view .. | exact dry_H _ | exact dry_pure _ | apply dry_bind | apply dry_mapM
    | intro _ | dsimp only
theorem dry_unboxed (p : Description G) (x : Key) (i : Party G) (r : RecoveryData G) : Dry (unboxed (T := T) p x i r) :=
  dry_bind (dry_check ..) fun _ => dry_unbox ..
theorem dry_root (z : Root G) : Dry (z.value (T := T)) := by cases z <;> exact dry_H _
theorem dry_trail (z : Trail G) : Dry (z.value (T := T)) := by
  cases z <;> rw [Trail.value]
  repeat' first
    | with_reducible first
      | exact dry_root _
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_away (x : Key) (a : Away G) : Dry (a.answer (T := T) x) := by
  cases a <;> rw [Away.answer]
  repeat' first
    | with_reducible first
      | exact dry_root _ | exact dry_trail _ | exact dry_hostSign ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_lift_map {p : Y T α} (f : Option α → β) (h : Dry p) : Dry (OptionT.lift (f <$> p.run) : Y T β) :=
  Law.calls_mono (calls_add (n := 0) (m := 0) (Law.calls_map.2 h) fun _ => calls_pure _) le_rfl
theorem dry_seatKem (x : Key) (gid : Dig) (q : Party G) : Dry (repairKem (T := T) x gid q) := dry_map _ (dry_H _)
theorem dry_stream (gid : Dig) (q : Party G) (key : Key) (j : Party G) (ct : G.W.kem.CT) : Dry (stream (T := T) gid q key j ct) :=
  dry_bind (dry_H _) fun _ => dry_H _
theorem dry_give (x : Key) (gid : Dig) (q : Party G) (a : Held G) (ek : G.W.kem.EK) : Dry (give (T := T) x gid q a ek) := by
  unfold give
  repeat' first
    | with_reducible first
      | exact dry_stream ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_offered (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (l : List (Party G × Parcel G)) : Dry (offered (T := T) gid q dk l) := by
  unfold offered
  repeat' first
    | with_reducible first
      | exact dry_stream ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_tested (P : Public G) (l : List (PieceSet G × Key)) : Dry (tested (T := T) P l) := by
  unfold tested
  repeat' first
    | with_reducible first
      | exact dry_seedId ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_rebox (x : Key) (gid : Dig) (q : Party G) (P : Public G) (l : List Key) : Dry (rebox (T := T) x gid q P l) := by
  unfold rebox
  repeat' first
    | with_reducible first
      | exact dry_load .. | exact dry_unbox ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_reopen (p : Description G) (x : Key) (q : Party G) (r : RecoveryData G) (b : Box) : Dry (reopen (T := T) p x q r b) := by
  unfold reopen
  repeat' first
    | with_reducible first
      | exact dry_check .. | exact dry_unbox ..
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_work (x : Key) (gid : Dig) (w : Work G) : Dry (w.answer (T := T) x gid) := by
  cases w <;> rw [Work.answer]
  repeat' first
    | with_reducible first
      | exact dry_pure _
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_abroad (w : Abroad G) : Dry (w.gid (T := T)) := by
  cases w <;> rw [Abroad.gid]
  repeat' first
    | with_reducible first
      | exact dry_root _
      | exact dry_H _ | exact dry_expand _ | exact dry_draw _ | exact dry_test _ | exact dry_need _ | exact dry_pure _ | exact dry_failure
      | apply dry_bind | apply dry_map | apply dry_discard | apply dry_ite | apply dry_elim | apply dry_mapM | apply dry_all
    | intro _ | dsimp only | split
theorem dry_bare (x : Key) (b : Bare) : Dry (b.answer (T := T) x) := by cases b <;> exact dry_H _
end Rime.Estimates.Repair.Recorded
