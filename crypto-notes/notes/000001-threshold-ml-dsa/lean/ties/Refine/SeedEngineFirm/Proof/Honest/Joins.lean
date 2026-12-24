import Refine.SeedEngineFirm.Proof.Honest.Joins.Desk
import Refine.SeedEngineFirm.Proof.Honest.Joins.Mirrors
import Refine.SeedEngineFirm.Proof.Honest.Joins.Prover
import Refine.SeedEngineFirm.Proof.Honest.Joins.Rules
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem deskMatches : DeskMatches := Joins.desk_matches
theorem proverSends : ProverSends := Joins.prover_sends
theorem mirrorsSplit : MirrorsSplit := Joins.mirrors_split
theorem mirrorsFit : MirrorsFit := Joins.mirrors_fit
theorem copiesFit : CopiesFit := Joins.copies_fit
theorem fillsKeep : FillsKeep := Joins.fills_keep
theorem rulesFollow : RulesFollow := Joins.rules_follow
end Refine.SeedEngineFirm.Proof
