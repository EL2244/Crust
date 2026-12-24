import Common.Hops.Proof.LawVal
import Common.Hops.Proof.LawComp
import Common.Hops.Proof.SolveBirth
import Common.Hops.Proof.HiddenTop
import Common.Hops.Proof.HiddenApart
import Common.Hops.Proof.BoxRedraw
import Common.Hops.Proof.BoxFactor
import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.Renyi
import Common.Hops.Proof.Table
import Ml87.Common.Hops.Proof.Basic
import Ml87.Common.Hops.Proof.On
import Ml87.Common.Hops.Proof.Eval
import Common.Hops.Proof.Mono
import Ml87.Common.Hops.Proof.Rules
import Ml87.Common.Hops.Proof.SolverShape
-- A copy of `Common.Hops.Main` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The tools for game hopping -/
namespace Common.Hop
theorem owns : Owns := Pass.owns
theorem passes : Passes := Pass.passes
theorem hides : Hides := Pass.hides
theorem tables : Tables := Moment.tables
theorem factors : Factors := Rule.factors fixes
theorem collides : Collides := Rule.collides plays fixes splits
theorem solves : Solves := Made.solves
theorem rulesPass : RulesPass := rules_pass
theorem rulesMeet : RulesMeet := rules_meet
end Common.Hop
