import Common.Hops.Proof.LawVal
import Graupel.Statement.Costs
open Common.Hop Graupel.Proof
/-! # Graupel: a cap on answers changes nothing for a program that stays within it -/
noncomputable section
namespace Graupel
open Classical Function Common
variable {Q S : Type} {R : Q → Type} [∀ x, Nonempty (R x)] {n : ℕ} (secret : PMF S) (answer : S → (x : Q) → PMF (R x))

theorem capped_chance {D : Prog Q R Bool} (h : Asks D n) :
    (oracleGame n secret answer).chance (fun _ => D) = (Sign.asked secret answer).chance fun _ => D := by
  rw [oracleGame, Sign.asked, chance_on, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg secret.bind (funext fun s => ?_))
  induction D generalizing n with
  | ret a => rfl
  | draw p k ih =>
    refine PMF.ext fun b => (PMF.bind_apply ..).trans ((tsum_congr fun y => ?_).trans (PMF.bind_apply ..).symm)
    by_cases z : p y = 0
    · simp [z]
    · exact congrArg (fun u : PMF Bool => p y * u b) (ih y (h y z))
  | ask x k ih =>
    obtain _ | n := n
    · exact absurd h.1 (by simp)
    · exact congrArg (answer s x).bind (funext fun y => ih y (h.2 y))
theorem capped_advantage {secret : Bool → PMF S} {answer : Bool → S → (x : Q) → PMF (R x)} {D : Prog Q R Bool} (h : Asks D n) :
    advantage (fun b => oracleGame n (secret b) (answer b)) D =
      Sign.gap (fun b => Sign.asked (secret b) (answer b)) D := by
  rw [advantage, capped_chance _ _ h, capped_chance _ _ h]; rfl
end Graupel
