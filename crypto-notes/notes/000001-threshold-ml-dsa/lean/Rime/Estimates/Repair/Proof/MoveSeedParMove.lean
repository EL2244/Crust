import Rime.Estimates.Repair.Proof.MoveSeedPar
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type} {k : Key}
attribute [local irreducible] gaussianSample
theorem par_root (z : Root G) : Par (T := T) k z.value z.value := by cases z <;> exact rfl
theorem par_trail (z : Trail G) : Par (T := T) k z.value z.value := by
  cases z
  all_goals
    rw [Trail.value]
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
theorem par_away (a : Away G) : Par (T := T) k (a.answer 0) (a.answer k) := by
  cases a
  all_goals
    unfold Away.answer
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
theorem par_inst (p : Description G) (i : Party G) (a : Run G) (r : Reply G) : Par (T := T) k (a.step p 0 i r) (a.step p k i r) := by
  cases a <;> cases r <;> first | exact par_failure | skip
  all_goals
    rw [Run.step, Run.step]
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
theorem par_spill (i : Party G) (a : Run G) (r : Reply G) : Par (T := T) k (a.spill i r) (a.spill i r) := by
  cases a <;> cases r <;> first | exact par_pure _ | skip
  all_goals
    rw [Run.spill]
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
theorem par_opened (p : Description G) (i : Party G) (r : RecoveryData G) :
    Par (T := T) k (unboxed p 0 i r) (unboxed p k i r) := by
  unfold unboxed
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
theorem par_seatKem (gid : Dig) (q : Party G) :
    Par (T := T) k (repairKem 0 gid q) (repairKem k gid q) := by
  unfold repairKem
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
theorem par_give (gid : Dig) (q : Party G) (a : Held G) (ek : G.W.kem.EK) :
    Par (T := T) k (give 0 gid q a ek) (give k gid q a ek) := by
  unfold give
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
theorem par_offered (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (l : List (Party G × Parcel G)) :
    Par (T := T) k (offered gid q dk l) (offered gid q dk l) := by
  unfold offered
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
theorem par_rebox (gid : Dig) (q : Party G) (P : Public G) (x : List Key) :
    Par (T := T) k (rebox 0 gid q P x) (rebox k gid q P x) := by
  unfold rebox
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
theorem par_reopen (p : Description G) (q : Party G) (r : RecoveryData G) (b : Box) :
    Par (T := T) k (reopen p 0 q r b) (reopen p k q r b) := by
  unfold reopen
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
theorem par_work (gid : Dig) (x : Work G) : Par (T := T) k (x.answer 0 gid) (x.answer k gid) := by
  cases x
  all_goals
    unfold Work.answer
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
theorem par_abroad (w : Abroad G) : Par (T := T) k w.gid w.gid := by
  cases w
  all_goals
    unfold Abroad.gid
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
theorem par_bare (x : Bare) : Par (T := T) k (x.answer 0) (x.answer k) := by cases x <;> exact rfl
theorem put_then {γ δ : Type} {p q : Y T α} {s s' : Option α → X T (Option β)} (h : Par k p q) (h' : ∀ o, (s o).via (put k) = s' o)
    {f : Option α → Option β → γ} {f' : Option α → Option β → δ} {F : δ → γ} (e : ∀ o b, f o b = F (f' o b)) :
    (q.run >>= fun o => f o <$> s' o) = F <$> (p.run >>= fun o => f' o <$> s o).via (put k) := by
  rw [Hop.via_bind, ← h, _root_.map_bind]
  refine congrArg _ (funext fun o => ?_)
  rw [Hop.via_map, ← h' o, Functor.map_map]; exact congrArg (· <$> _) (funext fun b => e o b)
end Rime.Estimates.Repair.Moves.Seed
