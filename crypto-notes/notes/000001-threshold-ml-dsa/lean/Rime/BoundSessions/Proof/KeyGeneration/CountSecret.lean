import Rime.BoundSessions.Proof.KeyGeneration.CountGame
import Rime.Proof.KeyGeneration.CountSecret
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Cost CostO CostO.le costO_bind costO_discard costO_elim costO_else costO_failure costO_forM costO_ite costO_lift costO_map costO_mapM costO_mk costO_pure cost_bind cost_call cost_each cost_elim cost_ite cost_map cost_pure cost_run cost_sample len_above len_below len_filter len_held len_led len_others len_parties len_sent len_zip plain_bind plain_call plain_corrupt plain_cost plain_mono two_le width width_le)
end Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α β Q : Type} {n m : ℕ}
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
theorem readImage_plain (V : Dig) (j : Party G) (x : Seed) : Law.Plain (fun _ => true) (readImage (T := T) lv V j x) 2 := by
  unfold readImage; split_ifs
  · exact ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩
  · exact plain_call _ one_le_two
theorem image_plain (V : Dig) (j : Party G) (x : Seed) : Law.Plain (fun _ => true) (read C' ld lv s (.image V j x)) 2 := by
  rw [read]; split
  · split_ifs
    exacts [trivial, plain_call _ one_le_two, readImage_plain ..]
  · exact readImage_plain ..
theorem plain_read (x : Point G) : Law.Plain (fun _ => true) (read C' ld lv s x) (width G) := by
  have one : 1 ≤ width G := one_le_two.trans two_le
  cases x
  case image => exact plain_mono (image_plain ..) two_le
  case rho V c =>
    rw [read]; split
    · split_ifs
      · refine plain_mono (plain_bind (m := 1) (plain_corrupt fun _ => plain_call _ le_rfl) fun _ => ?_) (le_max_right _ _)
        split_ifs
        exacts [trivial, plain_call _ le_rfl]
      all_goals exact plain_call _ one
    · exact plain_call _ one
  case coin => rw [read]; split_ifs <;> exact plain_call _ one
  case dealDigest => rw [read]; split <;> (try split_ifs) <;> exact plain_call _ one
  case pieceKey => rw [read]; split <;> (try split_ifs) <;> exact plain_call _ one
  all_goals exact plain_call _ one
theorem plain_ask (z : Ora T) : Law.Plain (fun _ => true) (ask C' ld lv s z) (width G) := by
  have one : 1 ≤ width G := one_le_two.trans two_le
  cases z
  · exact plain_read ..
  · rw [ask]; split_ifs
    exacts [trivial, plain_call _ one]
  all_goals exact plain_call _ one
theorem cost_read (x : Point G) : Cost (read C' ld lv s x) (G.width + 2) := (plain_cost (plain_read ..)).le width_le
theorem cost_ask (z : Ora T) : Cost (ask C' ld lv s z) (G.width + 2) := (plain_cost (plain_ask ..)).le width_le
theorem cost_hash (x : Point G) : CostO (hash C' ld lv s x) (G.width + 2) := costO_lift (cost_read ..)
theorem cost_base (z : Ora T) : Cost (base z) 1 := cost_call _
theorem cost_cell (c : Cell G) : Cost (cell (T := T) c) 1 := cost_call _
theorem cost_must (p : Prop) : CostO (must (T := T) p) 0 := by unfold must; split_ifs <;> trivial
theorem cost_got (o : Option α) : CostO (got (T := T) o) 0 := trivial
theorem cost_up {p : Low T α} (h : Cost p n) : CostO (up p) n := costO_lift h
theorem cost_drawOf (m : ℕ) (V : Dig) (x : DrawName G) : CostO (drawOf lv s m V x) 2 := by
  unfold drawOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_dealOf (m : ℕ) (x : Deal G) : CostO (dealOf lv s m x) 3 := by
  unfold dealOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _
      | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim
      | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite
      | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM
      | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _
      | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_starOf (a : Party G) : CostO (starOf s a) 0 := by
  unfold starOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM
      | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
      | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_kemOf (m : ℕ) : CostO (kemOf lv s m) 2 := by
  unfold kemOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip
      | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_coinOf  : CostO (coinOf lv s) 3 := by
  unfold coinOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_rootOf (a : Party G) : CostO (rootOf lv s a) 3 := by
  unfold rootOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_keyOf (a : Party G) : CostO (keyOf lv s a) 4 := by
  unfold keyOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM
      | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
      | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_siOf (V : Dig) : CostO (siOf ld lv s V) 3 := by
  unfold siOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip
      | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_pairOf (a j : Party G) (V : Dig) (i : ℕ) : CostO (pairOf lv s a j V i) 2 := by
  unfold pairOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_pairKeyOf (a j : Party G) : CostO (pairKeyOf lv s a j) 4 := by
  unfold pairKeyOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_ownF (a : Party G) (u : Use) : CostO (ownF lv s a u) 4 := by
  unfold ownF; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
      | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
      | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map
      | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | apply costO_mapM
      | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _ | exact len_sent _ _
      | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_bothF (a j : Party G) (u : Use) : CostO (bothF lv s a j u) 4 := by
  unfold bothF; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact costO_pure _ | exact costO_failure | exact cost_pure _
      | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard
      | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk | apply costO_lift | apply cost_bind
      | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each | apply cost_run | apply cost_up
      | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties | exact len_led _ | exact len_held _
      | exact len_sent _ _ | exact len_above _ | exact len_below _ | exact len_others _ | apply len_zip
      | apply len_filter
    | intro _ | dsimp only | split
  omega
theorem cost_kidOf (a : Party G) : CostO (kidOf lv s a) 5 := by
  unfold kidOf; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact costO_pure _ | exact costO_failure
      | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | intro _ | dsimp only | split
  omega
attribute [local irreducible] gaussianSample
theorem cost_triesOf (key : Key) (sid : Dig) (l : List (Fin 64)) (u : List Dig) : CostO (triesOf (T := T) C' key sid l u) l.length := by
  induction l generalizing u with
  | nil => exact costO_pure _
  | cons r l ih =>
    refine CostO.le (costO_bind (cost_up (cost_base (.h (.piece sid C' r)))) fun lab =>
      costO_bind (m := l.length) (cost_must (lab ∉ u)) fun _ => ?_) (by simp; omega)
    generalize PieceDist.draw _ _ = o
    cases o
    · exact (costO_pure _).le (Nat.zero_le _)
    · exact (costO_ite (costO_pure _) (ih _)).le (by omega)
theorem cost_serves (i : Party G) (k : Party G → Key) (x : Ask G T.P) : Cost (serves lv s i k x) 4 := by
  cases x
  · exact (cost_base _).le (by omega)
  · exact (cost_base _).le (by omega)
  · exact cost_map _ (cost_ownF ..)
  · exact (cost_ite (cost_map _ (cost_bothF ..)) (cost_pure _)).le (by omega)
end Rime.BoundSessions.Keygen
