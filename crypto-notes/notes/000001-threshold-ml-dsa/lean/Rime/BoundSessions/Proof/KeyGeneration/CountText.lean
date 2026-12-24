import Rime.BoundSessions.Proof.KeyGeneration.Plan
import Rime.Proof.KeyGeneration.CountTac
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (CostO CostO.le costO_bind costO_discard costO_elim costO_else costO_failure costO_forM costO_ite costO_lift costO_map costO_mapM costO_mk costO_pure cost_bind cost_call cost_each cost_elim cost_ite cost_map cost_pure cost_run cost_sample len_above len_below len_filter len_held len_led len_others len_parties len_sent len_zip width work)
end Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α ι : Type} {n k : ℕ}
theorem len_dealers (i : Party G) : (dealers i).length ≤ G.width := (List.length_filter_le _ _).trans (len_below i)
theorem cost_H (x : Point G) : CostO (H (T := T) x) 1 := costO_lift (cost_call _)
theorem cost_expand (x : Key) : CostO (expandA (T := T) x) 1 := costO_lift (cost_call _)
theorem cost_test (p : Prop) : CostO (test (T := T) p) 0 := by unfold test; split_ifs <;> trivial
theorem cost_need (o : Option α) : CostO (need (T := T) o) 0 := trivial
theorem cost_all {l : List ι} {f : ι → Y T Unit} (hl : l.length ≤ k) (h : ∀ i, CostO (f i) n) : CostO (all l f) (k * n) :=
  costO_forM hl h
attribute [local irreducible] gaussianSample
theorem cost_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : CostO (pieceTries (T := T) key sid C l) l.length := by
  induction l with
  | nil => rw [pieceTries]; exact costO_failure
  | cons r l ih =>
    rw [pieceTries]
    apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_need _ | exact ih | exact costO_pure _ | exact costO_failure | exact cost_pure _
        | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
        | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
        | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply costO_mapM
        | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
        | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
      | intro _ | dsimp only | split
    simp; omega
theorem cost_piece (x : Key) (sid : Dig) (C : PieceSet G) : CostO (piece (T := T) x sid C) 65 := by
  have h (key : Key) : CostO (pieceTries (T := T) key sid C (List.finRange 64)) 64 := by
    have := cost_tries (T := T) key sid C (List.finRange 64); rwa [List.length_finRange] at this
  unfold piece; exact costO_bind (cost_H (.pieceKey x sid C)) h
theorem cost_keyId (K : Key) (sid : Dig) (i j : Party G) : CostO (keyId (T := T) K sid i j) 1 := costO_bind (cost_H _) fun _ => costO_pure _
theorem cost_hostSign (x : Key) (c : String) (m : Dig) (r : Key) :
    CostO (identitySign (T := T) x c m r) 1 := by
  unfold identitySign; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
      | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
      | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_payload (rs : Dig) (i j : Party G) :
    CostO (dealSeeds (T := T) rs i j) G.width := by
  unfold dealSeeds; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
      | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
      | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_view (V : Dig) (m : ℕ) (e : Party G → Entry G) :
    CostO (view (T := T) V m e) (G.width + 1) := by
  unfold view; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
      | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
      | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_unbox (x : Key) (gid : Dig) (i : ℕ) (b : Box) :
    CostO (unbox (T := T) x gid i b) 2 := by
  unfold unbox; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
      | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
      | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_load (P : Public G) (i : Party G) (x : List Key) :
    CostO (load (T := T) P i x) (66 * G.width + 3) := by
  unfold load; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply costO_mapM | apply costO_forM
      | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _
      | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_check (p : Description G) (r : RecoveryData G) :
    CostO (check (T := T) p r) (G.width + 4) := by
  unfold check; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
      | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
      | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_recover (p : Description G) (x : Key) (i : Party G) (r : RecoveryData G) :
    CostO (BoundSessions.recover (T := T) p x i r) (67 * G.width + 9) := by
  unfold BoundSessions.recover; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _
      | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _
      | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_start (p : Description G) (x : Key) (i : Party G) :
    CostO (BoundSessions.start (T := T) p x i) (G.width * G.width + G.width + 6) := by
  unfold BoundSessions.start; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
      | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
      | exact cost_unbox .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply costO_mapM | apply costO_forM
      | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _
      | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  first | omega | (simp only [work, width, Nat.mul_add, Nat.mul_one, Nat.mul_zero, ← Nat.mul_max_mul_left, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, sq]; omega)
theorem cost_root (z : Root G) : CostO (z.value (T := T)) 1 := by cases z <;> exact cost_H _
theorem cost_trail (z : Trail G) : CostO (z.value (T := T)) 2 := by
  cases z
  · exact (cost_root _).le (by omega)
  · rw [Trail.value]; exact costO_bind (cost_root _) fun x => cost_H (.view x ..)
  · rw [Trail.value]; exact costO_bind (cost_H _) fun x => cost_H (.view x ..)
theorem cost_away (x : Key) (a : Away G) : CostO (a.answer (T := T) x) 7 := by
  cases a
  all_goals
    unfold Away.answer; apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece ..
        | exact cost_keyId .. | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
        | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
        | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _
        | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim
        | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite
        | apply cost_elim | apply cost_each | apply cost_run | apply costO_mapM | apply costO_forM | apply cost_all
        | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _
        | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
      | intro _ | dsimp only | split
    omega
end Rime.BoundSessions.Keygen
