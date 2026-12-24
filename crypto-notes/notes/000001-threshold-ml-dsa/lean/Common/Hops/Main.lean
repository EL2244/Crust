import Common.Hops.Proof.LawVal
import Common.Hops.Proof.LawComp
import Common.Hops.Proof.SolveBirth
import Common.Hops.Proof.HiddenTop
import Common.Hops.Proof.HiddenApart
import Common.Hops.Proof.BoxRedraw
import Common.Hops.Proof.BoxFactor
import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.Renyi
import Common.Hops.Proof.TableName
import Common.Hops.Proof.On
import Common.Hops.Proof.Eval
import Common.Hops.Proof.Mono
import Common.Hops.Proof.Rules
import Common.Hops.Proof.SolverShape
/-! # The tools for game hopping

`composes`, `plays`, `valued`, `simulates`, `fixes`, `splits`, `unrollLast` and `lasts` stand under these names in the
imported modules. -/
namespace Common.Hop
theorem owns : Owns := Pass.owns
theorem passes : Passes := Pass.passes
theorem meets : Meets := Pass.meets
theorem hides : Hides := Pass.hides
theorem renyiTools : Renyi := Moment.renyi
theorem tables : Tables := Moment.tables
theorem keys : Keys := Key.keyed
theorem keysApart : KeysApart := Key.keyedApart
theorem redraws : Redraws := Rule.redraws fixes
theorem factors : Factors := Rule.factors fixes
theorem collides : Collides := Rule.collides plays fixes splits
theorem renames : Renames := Moment.renames
theorem birthdays : Birthdays := Made.birthdays valued simulates
theorem solves : Solves := Made.solves
theorem stepsCompose : StepsCompose := Made.steps
theorem rulesPass : RulesPass := rules_pass
theorem rulesMeet : RulesMeet := rules_meet
end Common.Hop
