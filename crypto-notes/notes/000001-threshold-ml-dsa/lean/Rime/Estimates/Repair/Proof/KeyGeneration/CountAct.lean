import Rime.Estimates.Repair.Proof.KeyGeneration.CountSecret
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)
def Op.heavy : Op T → Bool | .name .. | .request .. => true | _ => false
theorem act_light (x : Op T) (h : x.heavy = false) : CostO (act C' ld lv s x) (8 * G.width + 80) := by
  have hn := n_le (G := G)
  cases x <;> simp [Op.heavy] at h
  case' own i y => cases y
  case' draw m V y => cases y
  case' deal m y => cases y
  all_goals
    first | rw [act] | (unfold act; dsimp only)
    apply CostO.le
    repeat' first
      | with_reducible first
        | exact cost_base _ | exact cost_cell _ | exact cost_must _ | exact cost_got _ | exact cost_drawOf ..
        | exact cost_dealOf .. | exact cost_starOf .. | exact cost_kemOf .. | exact cost_coinOf .. | exact cost_leadOf ..
        | exact cost_siOf .. | exact cost_pairOf .. | exact cost_hidAt .. | exact cost_keyOf .. | exact cost_settled ..
        | exact cost_triesOf .. | exact cost_readImage .. | exact cost_read .. | exact cost_ask .. | exact cost_hash ..
        | apply cost_seedsOf | exact costO_pure _ | exact costO_failure | exact cost_pure _ | exact cost_sample _
        | exact cost_call _ | apply costO_bind | apply costO_map | apply costO_discard | apply costO_ite
        | apply costO_elim | apply costO_mk | apply costO_lift | apply cost_bind | apply cost_map | apply cost_ite
        | apply cost_elim | apply cost_each | apply cost_run | apply cost_up | exact len_sent _ _ | exact len_held _
      | exact costO_failure.le (Nat.zero_le _) | exact (costO_pure _).le (Nat.zero_le _) | exact (cost_base _).le (by omega)
      | intro _ | dsimp only | split
    all_goals first | contradiction | omega | (simp only [List.length_finRange]; omega) | (simp; omega) | done
end Rime.Estimates.Repair.Still.Keygen
