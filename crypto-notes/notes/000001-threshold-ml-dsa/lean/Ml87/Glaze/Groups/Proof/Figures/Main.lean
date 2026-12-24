import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Join
import Ml87.Glaze.Groups.Proof.Figures.Reading
import Ml87.Glaze.Groups.Proof.Figures.Sound
import Ml87.Glaze.Groups.Proof.Figures.Row140
import Ml87.Glaze.Groups.Proof.Figures.Row141
import Ml87.Glaze.Groups.Proof.Figures.Row142
import Ml87.Glaze.Groups.Proof.Figures.Row143
import Ml87.Glaze.Groups.Proof.Figures.Row144
import Ml87.Glaze.Groups.Proof.Figures.Row145
import Ml87.Glaze.Groups.Proof.Figures.Row146
import Ml87.Glaze.Groups.Proof.Figures.Row147
import Ml87.Glaze.Groups.Proof.Figures.Row148
import Ml87.Glaze.Groups.Proof.Figures.Row149
import Ml87.Glaze.Groups.Proof.Figures.Row151
import Ml87.Glaze.Groups.Proof.Figures.Row153
import Ml87.Glaze.Groups.Proof.Figures.Row161
import Ml87.Glaze.Groups.Proof.Figures.Row162
import Ml87.Glaze.Groups.Proof.Figures.Row163
import Ml87.Glaze.Groups.Proof.Figures.Row164
import Ml87.Glaze.Groups.Proof.Figures.Row165
import Ml87.Glaze.Groups.Proof.Figures.Row166
import Ml87.Glaze.Groups.Proof.Figures.Row167
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.Main` for keys on small groups.
/-! # The joined form: the figures of the bound, proved -/
namespace Glaze.Game.Joined

theorem derived : Derived := Qty.derived
theorem figured : Figured := Qty.figured_of fun L h => by
  have := (by decide +kernel : ∀ L ∈ lines, L.number ∈ [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 153, 161, 162, 163, 164, 165, 166, 167]) L h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  exacts [Qty.Row140.passed.computed h e, Qty.Row141.passed.computed h e, Qty.Row142.passed.computed h e, Qty.Row143.passed.computed h e,
    Qty.Row144.passed.computed h e, Qty.Row145.passed.computed h e, Qty.Row146.passed.computed h e, Qty.Row147.passed.computed h e,
    Qty.Row148.passed.computed h e, Qty.Row149.passed.computed h e, Qty.Row151.passed.computed h e, Qty.Row153.passed.computed h e,
    Qty.Row161.passed.computed h e, Qty.Row162.passed.computed h e, Qty.Row163.passed.computed h e, Qty.Row164.passed.computed h e,
    Qty.Row165.passed.computed h e, Qty.Row166.passed.computed h e, Qty.Row167.passed.computed h e]
theorem specFigured : SpecFigured := figured _ Pingo.Scores.Twist.specNearHaar
theorem readingHolds : Reading := Qty.reading

end Glaze.Game.Joined
