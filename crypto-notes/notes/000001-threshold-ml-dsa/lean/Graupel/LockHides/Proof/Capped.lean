import Graupel.Statement.LockTies
import Graupel.LockHides.Proof.Cost
import Common.Hops.Proof.LawVal
/-! # The lock's problem under a cap on samples

A program that stays within the cap of `lockLwe` sees the same answers as in `problem`, so its advantage is the same.
Each reduction at Graupel's setting stays within that cap, by the count of samples in `Cost`. -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop

set_option exponentiation.threshold 600 in
theorem capped_chance (real : Bool) {D : Prog Unit (fun _ => LockSample) Bool} {n : ℕ}
    (h : Law.Calls (fun _ => true) D n) :
    (oracleGame (R := fun _ : Unit => LockSample) n lockSecret fun g _ => lockSample real g).chance (fun _ => D) =
      (problem (2 ^ 400) real).chance fun _ => D := by
  rw [oracleGame, problem, Common.Hop.chance_on, Common.Hop.chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg lockSecret.bind (funext fun s => ?_))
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
    · exact congrArg (lockSample real s).bind (funext fun y => ih y (h.2 y))

set_option exponentiation.threshold 600 in
theorem capped_problem : Capped := fun _ h =>
  congrArg₂ (fun a b : ℝ => |a - b|) (capped_chance true h).symm (capped_chance false h).symm

set_option exponentiation.threshold 600 in
theorem at_lockLwe : AtLockLwe := fun A => Finset.sum_congr rfl fun m _ => by
  refine capped_problem _ (Law.calls_mono ((cost.1 pick m).2.2 A ()) ?_)
  have : plantCount m ≤ 768 := cost.2.1 m
  show 2 ^ 60 * (plantCount m * 64) ≤ 2 ^ 60 * 768 * 64
  omega
end Graupel.Lock
