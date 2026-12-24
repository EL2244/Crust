import Graupel.Generator.Blocks.Statement
import Common.Hops.Proof.LawVal
/-! A cap on answers changes nothing for a program that stays within it. -/
noncomputable section
namespace Graupel.Generator.Blocks
open Common Classical

theorem capped (real : Bool) {D : Teller} {n : ℕ} (h : Law.Calls (fun _ => true) D n) :
    (oracleGame (R := fun _ : Unit => Streams × PlainBlock) n (unif GeneratorSeed) fun K _ => answer real K).chance (fun _ => D) =
      (game real).chance fun _ => D := by
  rw [oracleGame, game, Common.Hop.chance_on, Common.Hop.chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg (unif GeneratorSeed).bind (funext fun s => ?_))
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
    · exact congrArg (answer real s).bind (funext fun y => ih y (h.2 y))
theorem within_cap {D : Teller} (h : Law.Calls (fun _ => true) D (2 ^ 64)) :
    Graupel.advantage Graupel.generator D = advantage D :=
  congrArg₂ (fun a b : ℝ => |a - b|) (capped true h) (capped false h)
end Graupel.Generator.Blocks
