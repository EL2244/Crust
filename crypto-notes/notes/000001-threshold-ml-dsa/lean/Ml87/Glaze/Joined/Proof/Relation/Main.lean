import Ml87.Glaze.Joined.Proof.Relation.Complete
-- A copy of `Glaze.Joined.Proof.Relation.Main` at the constants of ML-DSA-87.
/-! # The claims on ranges and on the relation -/
namespace Glaze.Game.Joined

theorem ranges : Ranges := Relation.ranges
theorem lifts : Lifts := Relation.lifts
theorem keyLifts : KeyLifts := Relation.keyLifts

end Glaze.Game.Joined
