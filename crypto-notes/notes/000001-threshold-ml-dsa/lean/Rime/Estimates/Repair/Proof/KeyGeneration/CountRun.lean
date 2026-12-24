import Rime.Estimates.Repair.Proof.KeyGeneration.CountGame
import Rime.Estimates.Repair.Proof.KeyGeneration.CountUp
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {Q β ι : Type} {Rq : Q → Type}
theorem costO_foldlM {l : List ι} {f : β → ι → OptionT (Prog Q Rq) β} {c : ι → ℕ} (h : ∀ b a, CostO (f b a) (c a))
    (b : β) : CostO (l.foldlM f b) (l.map c).sum := by
  induction l generalizing b with
  | nil => exact costO_pure b
  | cons a l ih => rw [List.foldlM_cons, List.map_cons, List.sum_cons]; exact costO_bind (h b a) ih
theorem sum_lead (l : List (PieceSet G)) : ∑ a : Party G, (l.filter (dealer · = some a)).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons C l ih =>
    have e (a : Party G) : ((C :: l).filter (dealer · = some a)).length =
        (l.filter (dealer · = some a)).length + if dealer C = some a then 1 else 0 := by
      by_cases h : dealer C = some a <;> simp [List.filter_cons, h]
    have one : ∑ a : Party G, (if dealer C = some a then 1 else 0 : ℕ) ≤ 1 := by
      cases h : dealer C with
      | none => simp
      | some b => simp
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, List.length_cons]
    omega
theorem sum_led : ∑ a : Party G, (dealtBy a).length ≤ G.width := by
  simp only [dealtBy]; exact (sum_lead _).trans (by simpa using len_parts (G := G) (f := fun _ => true))
variable (C' : PieceSet G) (ld : Party G) (p : Description G) (i : Party G) (m : ℕ)
theorem cost_restOf' (j : Party G) : CostO (restOf (T := T) C' i m j) (dealtBy i).length := by
  unfold restOf
  have h : (sent i j).length ≤ (dealtBy i).length := List.length_filter_le _ _
  refine (costO_mapM h fun C => (costO_ite (costO_pure _) (cost_text (cost_H (.dealDraw 0 (.seed C)))) : CostO _ (max 0 1))).le ?_
  simp
theorem cost_third (V₂ : Dig) (e : Party G → SecondEntry G) (sid : Dig) (A : Mat) (R : Run G) :
    CostO (third (T := T) C' ld i m V₂ e sid A R) (G.width * (dealtBy i).length + 5 * G.width + 66 * (dealtBy i).length + 2) := by
  unfold third; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_H _ | exact cost_test _ | exact cost_need _ | exact cost_tries .. | exact cost_quit | exact cost_keep _
      | exact cost_restOf' .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_call _
      | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_run
      | apply cost_text | apply costO_mapM | exact len_above _ | apply len_zip | exact le_rfl
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (simp only [List.length_finRange]; ring_nf; omega) | (simp only [List.length_finRange]; norm_num; nlinarith) | done
theorem cost_thirds (V₂ : Dig) (e : Party G → SecondEntry G) (sid : Dig) (A : Mat) (R₀ : Run G) :
    CostO ((parties G).foldlM (fun R a => if Honest a then third (T := T) C' ld a (R.ms a) V₂ e sid A R else pure R) R₀)
      (6 * (G.width * G.width) + 68 * G.width) := by
  refine (costO_foldlM (f := fun R a => if Honest a then third (T := T) C' ld a (R.ms a) V₂ e sid A R else pure R)
    (c := fun a => G.width * (dealtBy a).length + 5 * G.width + 66 * (dealtBy a).length + 2) (fun R a => ?_) R₀).le ?_
  · exact (costO_ite (cost_third C' ld a (R.ms a) V₂ e sid A R) (costO_pure R)).le (max_le le_rfl (Nat.zero_le _))
  rw [parties, ← Fin.sum_univ_def]
  have h1 := sum_led (G := G); have h2 := n_le (G := G)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith [Nat.mul_le_mul_left G.width h1, Nat.mul_le_mul_right G.width h2]
theorem cost_onRun (R : Run G) (a : Repair.Run G) (r : Reply G) :
    CostO (onRun (T := T) C' ld p i m R a r) (7 * (G.width * G.width) + 90 * G.width + 30) := by
  cases a <;> cases r <;> first | exact costO_failure.le (Nat.zero_le _) | skip
  all_goals
    rw [onRun]; apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_H _ | exact cost_expand _ | exact cost_test _ | exact cost_need _ | exact cost_piece .. | exact cost_seedId ..
        | exact cost_hostSign .. | exact cost_payload .. | exact cost_view ..
        | exact cost_unbox .. | exact cost_load .. | exact cost_check .. | exact cost_root _ | exact cost_trail _
        | exact cost_quit | exact cost_keep _ | exact cost_thirds .. | exact cost_tries .. | exact cost_restOf .. | exact costO_pure _ | exact costO_failure
        | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
        | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
        | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
        | apply cost_run | apply cost_text | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
        | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
        | exact len_others _ | apply len_zip | apply len_filter
      | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
      | intro _ | dsimp only | split
    all_goals first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left, List.length_finRange]); ring_nf; omega) | done
theorem cost_upStep (s : Up T) (a : Repair.Run G) (r : Reply G) :
    CostO (step C' ld p i m s a r) (7 * (G.width * G.width) + 90 * G.width + 31) := by
  have go {x : W T (Message G × Option (Repair.Run G) × Option (Run G))} {b : Prop} {d : Decidable b} (h : CostO x (7 * (G.width * G.width) + 90 * G.width + 30)) :
      CostO (@ite _ b d (x <|> quit) x) (7 * (G.width * G.width) + 90 * G.width + 31) := (costO_ite (costO_else h cost_quit) h).le (by omega)
  unfold step
  refine go ?_
  split
  · exact (costO_bind (cost_keep _) fun _ => costO_bind (cost_replyOne ..) fun _ => costO_pure _).le (by omega)
  · exact costO_map _ (cost_onRun ..)
  · exact (costO_map _ (cost_replyThree ..)).le (by omega)
  · exact (costO_map _ (cost_text (cost_inst ..))).le (by omega)
theorem cost_upSpill (a : Repair.Run G) (r : Reply G) : CostO (spill (T := T) i m a r) (4 * G.width + 8) := by
  unfold spill; split
  · exact (costO_map _ (costO_mapM (len_below i) fun _ => costO_mk (cost_call _))).le (by omega)
  · exact cost_text (cost_spill ..)
theorem cost_meets (s : Up T) (P : Public G) (x : Offer G) : CostO (meets (T := T) i s P x) 1 := by
  unfold meets; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_seedId .. | exact costO_pure _ | apply costO_bind | apply costO_map | apply cost_text | apply costO_ite
    | exact (costO_pure _).le (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | omega | done
theorem cost_adopt (s : Up T) (r : RecoveryData G) {l : List (Offer G)} {k : ℕ} (hl : l.length ≤ k) :
    CostO (adopt p i s r l) (k + 68 * G.width + 11) := by
  unfold adopt
  refine (costO_bind (cost_text (cost_check p r)) fun g => costO_bind (cost_claim s r g) fun o => ?_ :
    CostO _ (G.width + 4 + (2 + (k + (67 * G.width + 5))))).le (by omega)
  split
  · exact (costO_bind (costO_mapM hl fun x => cost_meets i s r.publicValues x) fun _ => costO_pure _).le (by omega)
  · exact (costO_bind (cost_keep _) fun _ => costO_map _ (costO_lift (cost_via (k := 1)
      (cost_install _ _ ((List.length_filterMap_le _ _).trans hl)) (cost_route i 0)))).le (by omega)
end Rime.Estimates.Repair.Still.Keygen
