import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Join
import Ml87.Glaze.Joined.Proof.Figures.Reading
import Ml87.Glaze.Joined.Proof.Figures.Sound
import Ml87.Glaze.Joined.Proof.Figures.Row201
import Ml87.Glaze.Joined.Proof.Figures.Row202
import Ml87.Glaze.Joined.Proof.Figures.Row203
import Ml87.Glaze.Joined.Proof.Figures.Row204
import Ml87.Glaze.Joined.Proof.Figures.Row205
import Ml87.Glaze.Joined.Proof.Figures.Row206
import Ml87.Glaze.Joined.Proof.Figures.Row207
import Ml87.Glaze.Joined.Proof.Figures.Row221
import Ml87.Glaze.Joined.Proof.Figures.Row222
import Ml87.Glaze.Joined.Proof.Figures.Row223
import Ml87.Glaze.Joined.Proof.Figures.Row225
-- A copy of `Glaze.Joined.Proof.Figures.Main` at the constants of ML-DSA-87.
/-! # The joined form: the figures of the bound, proved -/
namespace Glaze.Game.Joined

theorem derived : Derived := Qty.derived
theorem figured : Figured := Qty.figured_of fun L h => by
  have := (by decide +kernel : ∀ L ∈ lines, L.number ∈ [201, 202, 203, 204, 205, 206, 207, 221, 222, 223, 225]) L h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e | e | e | e | e | e | e | e
  exacts [Qty.Row201.passed.computed h e, Qty.Row202.passed.computed h e, Qty.Row203.passed.computed h e, Qty.Row204.passed.computed h e,
    Qty.Row205.passed.computed h e, Qty.Row206.passed.computed h e, Qty.Row207.passed.computed h e, Qty.Row221.passed.computed h e,
    Qty.Row222.passed.computed h e, Qty.Row223.passed.computed h e, Qty.Row225.passed.computed h e]
theorem specFigured : SpecFigured := figured _ Pingo.Scores.Twist.specNearHaar
theorem readingHolds : Reading := Qty.reading

end Glaze.Game.Joined
