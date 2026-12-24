import Glaze.Centred.Pingo.Scores.Proof.Twist.Join
import Glaze.Joined.Proof.Figures.Reading
import Glaze.Joined.Proof.Figures.Sound
import Glaze.Joined.Proof.Figures.Row211
import Glaze.Joined.Proof.Figures.Row212
import Glaze.Joined.Proof.Figures.Row213
import Glaze.Joined.Proof.Figures.Row214
/-! # The joined form: the figures of the bound, proved -/
namespace Glaze.Game.Joined

theorem derived : Derived := Qty.derived
theorem figured : Figured := Qty.figured_of fun L h => by
  rcases (by decide +kernel : ∀ L ∈ lines, L.number = 211 ∨ L.number = 212 ∨ L.number = 213 ∨ L.number = 214) L h with e | e | e | e
  exacts [Qty.Row211.passed.computed h e, Qty.Row212.passed.computed h e, Qty.Row213.passed.computed h e, Qty.Row214.passed.computed h e]
theorem specFigured : SpecFigured := figured _ Pingo.Scores.Twist.specNearHaar
theorem readingHolds : Reading := Qty.reading

end Glaze.Game.Joined
