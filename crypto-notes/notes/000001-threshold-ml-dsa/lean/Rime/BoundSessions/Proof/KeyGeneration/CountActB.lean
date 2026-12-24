import Rime.BoundSessions.Proof.KeyGeneration.CountActA
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' CostO CostO.le calls costO_bind costO_discard costO_elim costO_else costO_failure costO_forM costO_ite costO_lift costO_map costO_mapM costO_mk costO_pure cost_bind cost_call cost_each cost_elim cost_ite cost_map cost_pure cost_run cost_sample len_above len_below len_filter len_held len_led len_others len_parties len_sent len_zip n_le plain_cost width)
end Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
theorem act_take (j i V ct) : CostO (act C' ld lv s (.take j i V ct)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | ((refine (?_ : CostO _ (2))); split <;> apply CostO.le) | omega
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_kid (a) : CostO (act C' ld lv s (.kid a)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_ids (a j) : CostO (act C' ld lv s (.ids a j)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_vs (a) : CostO (act C' ld lv s (.vs a)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_guessKid (a d) : CostO (act C' ld lv s (.guessKid a d)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_tries  : CostO (act C' ld lv s (.tries)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_image (V ims) : CostO (act C' ld lv s (.image V ims)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_guessSi (x) : CostO (act C' ld lv s (.guessSi x)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_showSi (l) : CostO (act C' ld lv s (.showSi l)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_opened (x) : CostO (act C' ld lv s (.opened x)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_load (i E k) : CostO (act C' ld lv s (.load i E k)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_close (i gid k seed) : CostO (act C' ld lv s (.close i gid k seed)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_name (gid vs) : CostO (act C' ld lv s (.name gid vs)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
theorem act_lock (a j V) : CostO (act C' ld lv s (.lock a j V)) (8 * G.width + 80) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
      | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
      | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
      | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf .. | exact cost_hash ..
      | exact cost_ask .. | exact plain_cost (image_plain ..) | exact cost_tries64 .. | exact costO_pure _
      | exact costO_failure | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind
      | apply costO_map | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
      | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
      | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
      | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
      | exact len_others _ | apply len_zip | apply len_filter
    | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
    | intro _ | dsimp only | split
  all_goals first | omega | (have := n_le (G := G); (try simp only [Nat.zero_max, Nat.max_zero]); omega)
end Rime.BoundSessions.Keygen
