import Rime.Estimates.Repair.Proof.Via
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {k : Key}
def put (k : Key) : (z : Ora T) → X T z.Ans
  | .h (.identity _) => call (Ora.h (.identity k)) | .h (.run _ V r) => call (Ora.h (.run k V r))
  | .h (.mac _ gid j x) => call (Ora.h (.mac k gid j x)) | .h (.box _ m) => call (Ora.h (.box k m))
  | .h (.mend _ gid x) => call (Ora.h (.mend k gid x))
  | z => call z
def Par (k : Key) (p q : Y T α) : Prop := p.run.via (put k) = q.run
theorem par_pure (a : α) : Par (T := T) k (pure a) (pure a) := rfl
theorem par_failure : Par (T := T) k (failure : Y T α) failure := rfl
theorem par_test (p : Prop) : Par (T := T) k (test p) (test p) := by unfold test; split_ifs <;> rfl
theorem par_need (o : Option α) : Par (T := T) k (need o) (need o) := rfl
theorem par_expand (x : Key) : Par (T := T) k (expandA x) (expandA x) := rfl
theorem par_sample (p : PMF α) : Par (T := T) k (OptionT.lift (sample p)) (OptionT.lift (sample p)) := rfl
theorem par_bind {p q : Y T α} {f g : α → Y T β} (h : Par k p q) (h' : ∀ a, Par k (f a) (g a)) : Par k (p >>= f) (q >>= g) :=
  (Hop.via_bind (put k) p.run _).trans (congrArg₂ _ h (funext fun | some a => h' a | none => rfl))
theorem par_map {p q : Y T α} (f : α → β) (h : Par k p q) : Par k (f <$> p) (f <$> q) := par_bind h fun _ => rfl
theorem par_discard {p q : Y T α} (h : Par k p q) : Par k (discard p) (discard q) := par_map _ h
theorem par_ite {p q p' q' : Y T α} {b : Prop} {d : Decidable b} (h : Par k p q) (h' : Par k p' q') :
    Par k (@ite _ b d p p') (@ite _ b d q q') := by split_ifs <;> assumption
theorem par_elim {o : Option ι} {p q : Y T α} {f g : ι → Y T α} (h : Par k p q) (h' : ∀ a, Par k (f a) (g a)) :
    Par k (o.elim p f) (o.elim q g) := by
  cases o
  exacts [h, h' _]
theorem par_mapM {l : List ι} {f g : ι → Y T α} (h : ∀ i, Par k (f i) (g i)) : Par k (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact par_pure _
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact par_bind (h i) fun _ => par_bind ih fun _ => par_pure _
theorem par_all {l : List ι} {f g : ι → Y T Unit} (h : ∀ i, Par k (f i) (g i)) : Par k (all l f) (all l g) := by
  induction l with
  | nil => exact par_pure _
  | cons i l ih => exact par_bind (h i) fun _ => ih
attribute [local irreducible] gaussianSample
theorem par_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : Par (T := T) k (pieceTries key sid C l) (pieceTries key sid C l) := by
  induction l with
  | nil => rw [pieceTries]; exact par_failure
  | cons r l ih =>
    rw [pieceTries]
    repeat' first
      | with_reducible first
        | exact ih
        | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
        | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
        | apply par_mapM | apply par_all
      | ((with_reducible change Par _ (H _) (H _)); exact rfl)
      | intro _ | dsimp only | split | exact rfl
theorem par_piece (x : Key) (sid : Dig) (C : PieceSet G) : Par (T := T) k (piece x sid C) (piece x sid C) :=
  par_bind (p := H (.pieceKey x sid C)) rfl fun _ => par_tries ..
theorem par_seedId (x : Key) (sid : Dig) (C : PieceSet G) : Par (T := T) k (seedId x sid C) (seedId x sid C) :=
  par_map _ (p := H (.pieceKey x sid C)) rfl
theorem par_stream (gid : Dig) (q : Party G) (key : Key) (j : Party G) (ct : G.W.kem.CT) :
    Par (T := T) k (stream gid q key j ct) (stream gid q key j ct) :=
  par_bind (p := H (.wrap key gid (number j) (number q) ct)) rfl fun _ => rfl
theorem par_tested (P : Public G) (l : List (PieceSet G × Key)) : Par (T := T) k (tested P l) (tested P l) :=
  par_mapM fun _ => par_bind (par_seedId ..) fun _ => par_pure _
theorem par_hostSign (c : String) (m : Dig) (r : Key) :
    Par k (identitySign (T := T) 0 c m r) (identitySign k c m r) := by
  unfold identitySign
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_payload (rs : Dig) (i j : Party G) :
    Par k (dealSeeds (T := T) rs i j) (dealSeeds rs i j) := by
  unfold dealSeeds
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_view (V : Dig) (m : ℕ) (e : Party G → Entry G) :
    Par k (view (T := T) V m e) (view V m e) := by
  unfold view
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_unbox (gid : Dig) (i : ℕ) (b : Box) :
    Par k (unbox (T := T) 0 gid i b) (unbox k gid i b) := by
  unfold unbox
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_load (P : Public G) (i : Party G) (x : List Key) :
    Par k (load (T := T) P i x) (load P i x) := by
  unfold load; simp only [noise_answer]
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_check (p : Description G) (r : RecoveryData G) :
    Par k (check (T := T) p r) (check p r) := by
  unfold check
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_recover (p : Description G) (i : Party G) (r : RecoveryData G) :
    Par k (recover (T := T) p 0 i r) (recover p k i r) := by
  unfold recover
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_start (p : Description G) (i : Party G) :
    Par k (start (T := T) p 0 i) (start p k i) := by
  unfold start
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_seedId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_stream .. | exact par_tested ..
      | exact par_root _ | exact par_trail _
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
end Rime.Estimates.Repair.Moves.Seed
