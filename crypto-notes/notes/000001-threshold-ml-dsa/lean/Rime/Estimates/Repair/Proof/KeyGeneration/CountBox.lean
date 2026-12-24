import Rime.Estimates.Repair.Proof.KeyGeneration.CountAct
import Rime.Estimates.Repair.Proof.KeyGeneration.CountCover
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem ask_plain (lv : ℕ) (s : Box' T) (z : Ora T) : Law.Plain (fun _ => true) (ask ld lv s z) (width G) := plain_ask ..
theorem len_seats_n : (parties G).length ≤ G.n := by simp [parties]
theorem act_name (lv : ℕ) (s : Box' T) (gid : Dig) (vs : Party G → Option G.W.identity.VK) :
    CostO (act C' ld lv s (.name gid vs)) (G.n * ((3 * #(cover C') + 1) * (G.n + 1))) := by
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_must _ | exact cost_got _ | exact cost_settled .. | exact cost_starOf ..
      | exact cost_via (cost_noise ..) (cost_serves_cover C' lv s _ _) | exact costO_pure _ | apply costO_bind | apply costO_map
      | apply costO_discard | apply costO_ite | apply costO_mk | apply costO_lift | apply cost_up | apply costO_mapM
      | exact len_seats_n
    | exact (costO_pure _).le (Nat.zero_le _) | intro _ | dsimp only | split
  all_goals first | (simp; done) | omega | done
theorem act_request (fit : Fit T C' ld w) (lv : ℕ) (s : Box' T) (i : Party G) (l : ℕ × ℕ) (free : Bool) (x : T.Req) :
    CostO (act C' ld lv s (.request i l free x)) ((3 * #(cover C') + 1) * w) := by
  have hw g a r x l : Cost (T.step g a r x l) w := (fit.work g a r x l).1
  rw [act]; apply CostO.le
  repeat' first
    | with_reducible first
      | exact cost_must _ | exact cost_got _ | exact cost_settled .. | exact cost_via (hw ..) (cost_serves_cover C' lv s _ _)
      | exact costO_pure _ | apply costO_bind | apply costO_map | apply costO_mk | apply costO_lift | apply cost_up
    | intro _ | dsimp only | split
  all_goals first | (simp; done) | omega | done
theorem act_calls (fit : Fit T C' ld w) (lv : ℕ) (s : Box' T) (x : Op T) :
    Law.Calls (fun _ => true) (act C' ld lv s x).run (work G w) := by
  have hS := serves_le C' fit.wide fit.sub
  show CostO _ _
  cases h : x.heavy
  · have := Nat.le_self_pow (n := 2) (by norm_num) (G.width + 1)
    exact (act_light C' ld lv s x h).le ((show 8 * G.width + 80 ≤ 200 * (G.width + 1) ^ 2 by omega).trans (Nat.le_add_right _ _))
  · cases x <;> simp [Op.heavy] at h
    · refine (act_name lv s ..).le ?_
      rw [show ∀ a b : ℕ, a * (b * (a + 1)) = b * (a * (a + 1)) from fun a b => by ring]
      calc _ ≤ (2 * (G.n * (G.n + 1)) + 8) * (G.n * (G.n + 1)) := Nat.mul_le_mul_right _ hS
        _ ≤ (2 * (G.n * (G.n + 1)) + 8) * (G.n * (G.n + 1) + w) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        _ ≤ work G w := Nat.le_add_left _ _
    · refine (act_request fit lv s ..).le ?_
      calc _ ≤ (2 * (G.n * (G.n + 1)) + 8) * w := Nat.mul_le_mul_right _ hS
        _ ≤ (2 * (G.n * (G.n + 1)) + 8) * (G.n * (G.n + 1) + w) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        _ ≤ work G w := Nat.le_add_left _ _
theorem answer_calls (fit : Fit T C' ld w) (lv : ℕ) (x : Op T) (s : Box' T) :
    Law.Calls (fun _ => true) (answer C' ld lv x s) (work G w) := by
  have r (y : Op T) : Cost (refuse C' ld lv s y) (work G w) :=
    (cost_ite (cost_pure _) (cost_map _ (act_calls fit lv s y))).le (by omega)
  cases x
  case pub => exact (cost_map _ (cost_ask ..)).le ((show G.width + 2 ≤ 200 * (G.width + 1) ^ 2 by nlinarith).trans (Nat.le_add_right _ _))
  all_goals exact r _
end Rime.Estimates.Repair.Still.Keygen
