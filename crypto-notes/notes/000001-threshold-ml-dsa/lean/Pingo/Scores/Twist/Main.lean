import Pingo.Scores.Proof.Twist.Join

/-! # The computed rotation: the theorems -/
namespace Pingo.Scores

theorem coupling : Coupling := Twist.coupling
theorem rareVoid : RareVoid := Twist.rareVoid
theorem printedHolds : Printed := Twist.printed'
theorem printedTurns : PrintedTurns := Twist.printedTurns
theorem specNearHaar : Glaze.Game.SpecNearHaar := Twist.specNearHaar

end Pingo.Scores
