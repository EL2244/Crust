import Rime.BoundSessions.Proof.KeyGeneration.CountActB
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Cost CostO CostO.le Fit calls costO_bind costO_discard costO_elim costO_else costO_failure costO_forM costO_ite costO_lift costO_map costO_mapM costO_mk costO_pure cost_bind cost_call cost_each cost_elim cost_ite cost_map cost_pure cost_run cost_sample cost_via hops len_above len_below len_filter len_held len_led len_others len_parties len_sent len_zip width work)
end Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem read_plain (lv : ℕ) (s : Box' T) (x : Point G) : Law.Plain (fun _ => true) (read C' ld lv s x) (width G) := plain_read ..
theorem ask_plain (lv : ℕ) (s : Box' T) (z : Ora T) : Law.Plain (fun _ => true) (ask C' ld lv s z) (width G) := plain_ask ..
theorem act_calls (fit : Fit T C' ld w) (lv : ℕ) (s : Box' T) (x : Op T) :
    Law.Calls (fun _ => true) (act C' ld lv s x).run (work G w) := by
  have hw g a r x l : Cost (T.step g a r x l) w := (fit.work g a r x l).1
  show CostO _ _
  cases x
  case pub => exact (costO_map _ (cost_up (cost_ask ..))).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case quit => exact costO_failure.le (Nat.zero_le _)
  case request =>
    rw [act]; apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
        | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf ..
        | exact cost_rootOf .. | exact cost_keyOf .. | exact cost_siOf .. | exact cost_pairOf ..
        | exact cost_pairKeyOf .. | exact cost_ownF .. | exact cost_bothF .. | exact cost_kidOf ..
        | exact cost_via (hw ..) (cost_serves _ _ _ _) | exact costO_pure _ | exact costO_failure
        | exact cost_pure _ | exact cost_sample _ | exact cost_call _ | apply costO_bind | apply costO_map
        | apply costO_discard | apply costO_ite | apply costO_elim | apply costO_else | apply costO_mk
        | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite | apply cost_elim | apply cost_each
        | apply cost_run | apply cost_up | apply costO_mapM | apply costO_forM | apply cost_all | exact len_parties
        | exact len_led _ | exact len_held _ | exact len_sent _ _ | exact len_above _ | exact len_below _
        | exact len_others _ | apply len_zip | apply len_filter
      | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _)
      | intro _ | dsimp only | split
    first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega)
  case own => exact (act_own ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case make => exact (act_make ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case watch => exact (act_watch ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case draw => exact (act_draw ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case deal => exact (act_deal ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case dealt => exact (act_dealt ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case ek => exact (act_ek ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case dec => exact (act_dec ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case coinDig => exact (act_coinDig ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case star => exact (act_star ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case toss => exact (act_toss ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case seen => exact (act_seen ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case send => exact (act_send ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case take => exact (act_take ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case kid => exact (act_kid ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case ids => exact (act_ids ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case vs => exact (act_vs ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case guessKid => exact (act_guessKid ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case tries => exact (act_tries ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case image => exact (act_image ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case guessSi => exact (act_guessSi ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case showSi => exact (act_showSi ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case opened => exact (act_opened ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case load => exact (act_load ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case close => exact (act_close ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case name => exact (act_name ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  case lock => exact (act_lock ..).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
theorem answer_calls (fit : Fit T C' ld w) (lv : ℕ) (x : Op T) (s : Box' T) :
    Law.Calls (fun _ => true) (answer C' ld lv x s) (work G w) := by
  have r (y : Op T) : Cost (refuse C' ld lv s y) (work G w) :=
    (cost_ite (cost_pure _) (cost_map _ (act_calls fit lv s y))).le (by omega)
  cases x
  case pub => exact (cost_map _ (cost_ask ..)).le (by first | omega | ((try simp only [work, Nat.mul_add, ← Nat.mul_max_mul_left]); (try ring_nf); omega))
  all_goals exact r _
end Rime.BoundSessions.Keygen
