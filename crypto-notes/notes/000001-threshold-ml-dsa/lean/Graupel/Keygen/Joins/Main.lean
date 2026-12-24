import Graupel.Keygen.Joins.Proof.Engine.Top
import Graupel.Keygen.Joins.Proof.Wire.Top
import Graupel.Keygen.Joins.Proof.Many.Second
import Graupel.Keygen.Joins.Proof.Many.Costs
import Graupel.Keygen.Joins.Proof.Own.Top
import Graupel.Keygen.Joins.Proof.Committees.Top
import Graupel.Keygen.Joins.Proof.Stores
/-! # Key generation followed by any later game: the theorems -/
namespace Graupel.Keygen.Joins.Main
theorem to_ideal : Whole.Joins.ToIdeal := Whole.Joins.Top.toIdeal
theorem costs : Whole.Joins.Costs := Whole.Joins.Top.costs
theorem on_random : Links.Joins.OnRandom := Links.Joins.onRandom
theorem wire_costs : Links.Joins.Costs := Links.Joins.costs
theorem wire_to_ideal : Links.Joins.ToIdeal := Links.Joins.toIdeal_of to_ideal
theorem guess : Links.Joins.Guess := Links.Joins.guess
theorem guess_costs : Links.Joins.GuessCosts := Links.Joins.guessCosts
theorem all_rounds : Links.Joins.Own.ToIdeal := Links.Joins.Own.toIdeal_of guess guess_costs on_random wire_costs to_ideal costs
theorem counts : Links.Joins.Own.Counts := Links.Joins.Own.counts_of guess_costs wire_costs costs
theorem carries : Links.Joins.Own.Carries := Links.Joins.Own.carries_of guess guess_costs on_random wire_costs to_ideal costs
theorem stores_agree : Stores.Agree := Stores.agree_of carries
theorem stores_fit : Stores.Fit := Stores.fit_of carries
theorem seated : Links.Joins.Committee.Seated := Links.Joins.Committee.seated_eq
theorem caps : Links.Joins.Committee.Caps := Links.Joins.Committee.caps
theorem committees : Links.Joins.Committee.Carries := Links.Joins.Committee.carries_of carries
end Graupel.Keygen.Joins.Main
