import Rime.BoundSessions.Proof.KeyGeneration.CountGame
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Cost CostO CostO.le costO_bind costO_discard costO_elim costO_else costO_failure costO_forM costO_ite costO_lift costO_map costO_mapM costO_mk costO_pure cost_bind cost_call cost_each cost_elim cost_ite cost_map cost_pure cost_run cost_sample cost_via len_above len_below len_filter len_held len_led len_others len_parties len_sent len_zip width work)
end Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type} {n : ℕ}
theorem cost_route (i : Party G) (m : ℕ) (z : Ora T) : Cost (route i m z) 1 := by
  unfold route; split <;> first | exact cost_map _ (cost_call _) | exact cost_call _
theorem cost_text {i : Party G} {m : ℕ} {p : Y T α} (h : CostO p n) : CostO (text i m p) n :=
  (cost_via h (cost_route i m)).le (by omega)
theorem cost_quit : CostO (quit : W T α) 1 := cost_map _ (cost_call _)
theorem cost_keep (p : Prop) : CostO (keep (T := T) p) 1 := (costO_ite (costO_pure _) cost_quit).le (by omega)
variable (C' : PieceSet G) (ld : Party G) (p : Description G) (i : Party G) (m : ℕ)
theorem cost_restOf (j : Party G) :
    CostO (restOf (T := T) C' i m j) (G.width) := by
  unfold restOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
      | exact cost_quit | exact cost_keep _ | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_text
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | exact len_dealers _ | apply len_zip
      | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_upStart (b : Bool) :
    CostO (start (T := T) C' p i m b) (1 * (G.width * G.width) + 1 * G.width + 4) := by
  unfold start; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
      | exact cost_quit | exact cost_keep _ | exact cost_restOf .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_text | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | exact len_dealers _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_found (s : Up T) (V : Dig) (e : Party G → FirstEntry) :
    CostO (found i m s V e) (G.width + 3) := by
  unfold found; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
      | exact cost_quit | exact cost_keep _ | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_text
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | exact len_dealers _ | apply len_zip
      | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_replyOne (s : Up T) (x : FirstEntry) (e : Party G → FirstEntry) :
    CostO (replyOne p i m s x e) (1 * (G.width * G.width) + 2 * G.width + 12) := by
  unfold replyOne; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
      | exact cost_quit | exact cost_keep _ | exact cost_found .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_text | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | exact len_dealers _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_replyThree (V : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (k : Party G → Dig × Dig) (x : ThirdEntry G) (e : Party G → ThirdEntry G)
    (y : Party G → Parcel G) :
    CostO (replyThree (T := T) p i m V e₁ rho sid k x e y) (10 * G.width + 4) := by
  unfold replyThree; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
      | exact cost_quit | exact cost_keep _ | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_text
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | exact len_dealers _ | apply len_zip
      | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_claim (s : Up T) (r : RecoveryData G) (g : Group G) :
    CostO (claim s r g) (2) := by
  unfold claim; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
      | exact cost_quit | exact cost_keep _ | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_text
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | exact len_dealers _ | apply len_zip
      | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | ((refine (?_ : CostO _ (2))); split <;> apply CostO.le) | omega
  all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_upRecover (s : Up T) (r : RecoveryData G) :
    CostO (recover p i s r) (68 * G.width + 16) := by
  unfold recover; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
      | exact cost_quit | exact cost_keep _ | exact cost_claim .. | exact cost_recover .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_text | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | exact len_dealers _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | ((refine (?_ : CostO _ (67 * G.width + 10))); split <;> apply CostO.le) | omega
  all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_onRun (R : Run G) (a : BoundSessions.Run G) (r : Reply G) :
    CostO (onRun (T := T) C' ld p i m R a r) (1 * (G.width * G.width) + 90 * G.width + 30) := by
  cases a <;> cases r <;> first | exact costO_failure.le (Nat.zero_le _) | skip
  all_goals
    rw [onRun]; apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
        | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
        | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
        | exact cost_quit | exact cost_keep _ | exact cost_restOf .. | exact costO_pure _ | exact costO_failure
        | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
        | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
        | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
        | apply cost_run | apply cost_text | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
        | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
        | exact len_others _ | exact len_dealers _ | apply len_zip | apply len_filter
      | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
      | intro _ | dsimp only | split
    all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); ring_nf; omega)
theorem cost_upStep (s : Up T) (a : BoundSessions.Run G) (r : Reply G) :
    CostO (step C' ld p i m s a r) (1 * (G.width * G.width) + 90 * G.width + 31) := by
  have go {x : W T (Message G × Option (BoundSessions.Run G) × Option (Run G))} {b : Prop} {d : Decidable b} (h : CostO x (1 * (G.width * G.width) + 90 * G.width + 30)) :
      CostO (@ite _ b d (x <|> quit) x) (1 * (G.width * G.width) + 90 * G.width + 31) := (costO_ite (costO_else h cost_quit) h).le (by omega)
  unfold step
  refine go ?_
  split
  · exact (costO_bind (cost_keep _) fun _ => costO_bind (cost_replyOne ..) fun _ => costO_pure _).le (by omega)
  · exact costO_map _ (cost_onRun ..)
  · exact (costO_map _ (cost_replyThree ..)).le (by omega)
  · exact (costO_map _ (cost_text (cost_inst ..))).le (by omega)
theorem cost_upSpill (a : BoundSessions.Run G) (r : Reply G) : CostO (spill (T := T) i m a r) (4 * G.width + 8) := by
  unfold spill; split
  · exact (costO_map _ (costO_mapM (len_below i) fun _ => costO_mk (cost_call _))).le (by omega)
  · exact cost_text (cost_spill ..)
end Rime.BoundSessions.Keygen
