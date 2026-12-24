import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import RimeCapped.Statement.Keygen.Game
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace RimeCapped.Keygen.Hops.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {k : Key}
def put (k : Key) : (z : Ora T) → X T z.Ans
  | .h (.identity _) => call (Ora.h (.identity k)) | .h (.run _ V r) => call (Ora.h (.run k V r))
  | .h (.mac _ gid j x) => call (Ora.h (.mac k gid j x)) | .h (.box _ m) => call (Ora.h (.box k m))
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
theorem par_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) (seen : List G.Samples) :
    Par (T := T) k (pieceTries key sid C l seen) (pieceTries key sid C l seen) := by
  induction l generalizing seen with
  | nil => rw [pieceTries]; exact par_failure
  | cons r l ih =>
    rw [pieceTries]
    repeat' first
      | with_reducible first
        | exact ih _ | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
        | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
        | apply par_mapM | apply par_all
      | ((with_reducible change Par _ (H _) (H _)); exact rfl)
      | intro _ | dsimp only | split | exact rfl
theorem par_piece (x : Key) (sid : Dig) (C : PieceSet G) : Par (T := T) k (piece x sid C) (piece x sid C) :=
  par_bind (p := H (.pieceKey x sid C)) rfl fun _ => par_tries ..
theorem par_pieceAt (x : Key) (sid : Dig) (C : PieceSet G) (b : Fin 256) : Par (T := T) k (pieceAt x sid C b) (pieceAt x sid C b) :=
  par_bind (par_need _) fun r => par_bind (p := H (.pieceKey x sid C)) rfl fun _ => par_bind (p := H (.piece sid C r)) rfl fun _ => par_need _
theorem par_keyId (K : Key) (sid : Dig) (i j : Party G) :
    Par k (keyId (T := T) K sid i j) (keyId K sid i j) := by
  unfold keyId
  repeat' first
    | with_reducible first
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_hostSign (c : String) (m : Dig) (r : Key) :
    Par k (identitySign (T := T) 0 c m r) (identitySign k c m r) := by
  unfold identitySign
  repeat' first
    | with_reducible first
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
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_load (P : Public G) (i : Party G) (x : Bytes) :
    Par k (load (T := T) P i x) (load P i x) := by
  unfold load
  repeat' first
    | with_reducible first
      | exact par_pieceAt .. | exact par_keyId .. | exact par_pure _ | exact par_failure | exact par_test _
      | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
      | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_check (p : Description G) (r : RecoveryData G) :
    Par k (check (T := T) p r) (check p r) := by
  unfold check
  repeat' first
    | with_reducible first
      | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _ | exact par_expand _
      | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite | apply par_elim
      | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_recover (p : Description G) (i : Party G) (r : RecoveryData G) :
    Par k (Keygen.recover (T := T) p 0 i r) (Keygen.recover p k i r) := by
  unfold Keygen.recover
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_keyId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_pure _ | exact par_failure
      | exact par_test _ | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
      | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_start (p : Description G) (i : Party G) :
    Par k (Keygen.start (T := T) p 0 i) (Keygen.start p k i) := by
  unfold Keygen.start
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_keyId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _
      | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite
      | apply par_elim | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem par_root (z : Root G) : Par (T := T) k z.value z.value := by cases z <;> exact rfl
theorem par_trail (z : Trail G) : Par (T := T) k z.value z.value := by
  cases z
  all_goals
    rw [Trail.value]
    repeat' first
      | with_reducible first
        | exact par_root _ | exact par_pure _ | exact par_failure | exact par_test _ | exact par_need _
        | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map | apply par_discard | apply par_ite
        | apply par_elim | apply par_mapM | apply par_all
      | ((with_reducible change Par _ (H _) (H _)); exact rfl)
      | intro _ | dsimp only | split | exact rfl
theorem par_away (a : Away G) : Par (T := T) k (a.answer 0) (a.answer k) := by
  cases a
  all_goals
    unfold Away.answer
    repeat' first
      | with_reducible first
        | exact par_piece .. | exact par_keyId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
        | exact par_unbox .. | exact par_root _ | exact par_trail _ | exact par_pure _ | exact par_failure
        | exact par_test _ | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
        | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
      | ((with_reducible change Par _ (H _) (H _)); exact rfl)
      | intro _ | dsimp only | split | exact rfl
theorem par_inst (p : Description G) (i : Party G) (a : Run G) (r : Reply G) : Par (T := T) k (a.step p 0 i r) (a.step p k i r) := by
  cases a <;> cases r <;> first | exact par_failure | skip
  all_goals
    rw [Run.step, Run.step]
    repeat' first
      | with_reducible first
        | exact par_piece .. | exact par_keyId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
        | exact par_unbox .. | exact par_load .. | exact par_pure _ | exact par_failure | exact par_test _
        | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
        | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
      | ((with_reducible change Par _ (H _) (H _)); exact rfl)
      | intro _ | dsimp only | split | exact rfl
theorem par_spill (i : Party G) (a : Run G) (r : Reply G) : Par (T := T) k (a.spill i r) (a.spill i r) := by
  cases a <;> cases r <;> first | exact par_pure _ | skip
  all_goals
    rw [Run.spill]
    repeat' first
      | with_reducible first
        | exact par_piece .. | exact par_keyId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
        | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_pure _ | exact par_failure | exact par_test _
        | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
        | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
      | ((with_reducible change Par _ (H _) (H _)); exact rfl)
      | intro _ | dsimp only | split | exact rfl
theorem par_opened (p : Description G) (i : Party G) (r : RecoveryData G) : Par (T := T) k (unboxed p 0 i r) (unboxed p k i r) := by
  unfold unboxed
  repeat' first
    | with_reducible first
      | exact par_piece .. | exact par_keyId .. | exact par_hostSign .. | exact par_payload .. | exact par_view ..
      | exact par_unbox .. | exact par_load .. | exact par_check .. | exact par_pure _ | exact par_failure | exact par_test _
      | exact par_need _ | exact par_expand _ | exact par_sample _ | apply par_bind | apply par_map
      | apply par_discard | apply par_ite | apply par_elim | apply par_mapM | apply par_all
    | ((with_reducible change Par _ (H _) (H _)); exact rfl)
    | intro _ | dsimp only | split | exact rfl
theorem put_then {γ δ : Type} {p q : Y T α} {s s' : Option α → X T (Option β)} (h : Par k p q) (h' : ∀ o, (s o).via (put k) = s' o)
    {f : Option α → Option β → γ} {f' : Option α → Option β → δ} {F : δ → γ} (e : ∀ o b, f o b = F (f' o b)) :
    (q.run >>= fun o => f o <$> s' o) = F <$> (p.run >>= fun o => f' o <$> s o).via (put k) := by
  rw [Hop.via_bind, ← h, _root_.map_bind]
  refine congrArg _ (funext fun o => ?_)
  rw [Hop.via_map, ← h' o, Functor.map_map]; exact congrArg (· <$> _) (funext fun b => e o b)
end RimeCapped.Keygen.Hops.Seed
