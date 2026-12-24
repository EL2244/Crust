import Glaze.Joined.Proof.Relation.Complete
/-! # The claims on ranges and on the relation -/
namespace Glaze.Game.Joined

theorem ranges : Ranges := Relation.ranges
theorem lifts : Lifts := Relation.lifts
theorem keyLifts : KeyLifts := Relation.keyLifts

end Glaze.Game.Joined
