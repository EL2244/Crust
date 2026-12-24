import Ml87.Glaze.Groups.Renewal.Proof.Prices
import Ml87.Glaze.Groups.Renewal.Proof.Chain
import Ml87.Glaze.Groups.Renewal.Proof.Tie
/-! # A key on small groups, renewed: the theorems

Three steps of proofs/glaze-renewal.md: Lemma R1 (a) with the prices, the split of a look in Lemma R3, and the test on dealt shares in Lemma R5. No game, reduction to MLWE or bound on forgery is stated here. -/
namespace Ml87.Glaze.Groups.Renewal
open _root_.Glaze.Game.Joined

theorem orbits : Renewal.Orbits := _root_.Glaze.Game.Joined.Renewal.orbits
theorem shifts : Renewal.Shifts := _root_.Glaze.Game.Joined.Renewal.shifts
theorem grid : Renewal.Grid := _root_.Glaze.Game.Joined.Renewal.grid
theorem evenShift : Renewal.EvenShift := _root_.Glaze.Game.Joined.Renewal.evenShift
theorem table : Renewal.Table := _root_.Glaze.Game.Joined.Renewal.table
theorem widens : Renewal.Widens := _root_.Glaze.Game.Joined.Renewal.widens
theorem budget : Renewal.Budget := _root_.Glaze.Game.Joined.Renewal.budget
theorem first : Renewal.First := _root_.Glaze.Game.Joined.Renewal.first
theorem split : Renewal.Split := _root_.Glaze.Game.Joined.Renewal.split
theorem copies : Renewal.Copies := _root_.Glaze.Game.Joined.Renewal.copies
theorem chain : Renewal.Chain := _root_.Glaze.Game.Joined.Renewal.chain
theorem extField : Renewal.ExtField := _root_.Glaze.Game.Joined.Renewal.extField
theorem dual : Renewal.Dual := _root_.Glaze.Game.Joined.Renewal.dual
theorem honest : Renewal.Honest := _root_.Glaze.Game.Joined.Renewal.honest
theorem ties : Renewal.Ties := _root_.Glaze.Game.Joined.Renewal.ties
theorem figures : Renewal.Figures := _root_.Glaze.Game.Joined.Renewal.figures

end Ml87.Glaze.Groups.Renewal
