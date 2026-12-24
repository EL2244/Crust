import Pingo.Relation.Statement
import Pingo.Relation.Proof.Scores
import Pingo.Coin.Proof.Rows

/-! # Pingo: the relation, top theorems -/
namespace Pingo.Relation

theorem order : Order := order_holds
theorem undone : Undone := undone_holds
theorem pointsShare : PointsShare := pointsShare_holds
theorem entryBound : EntryBound := entryBound_holds
theorem bounded : Bounded := bounded_holds
theorem counts : Counts := counts_holds
theorem norm : Norm := norm_holds
theorem batch : Batch := batch_holds
theorem lastPlace : LastPlace := lastPlace_holds
theorem maps : Maps := maps_holds
theorem affine : Affine := affine_holds
theorem carries : Carries := carries_holds
theorem rowsTuned : RowsTuned := rowsTuned_holds
theorem allTuned : AllTuned := fun r h => rowsTuned_holds r (Coin.Proof.rowValues r h) (Coin.Proof.rowSizes.2 r h)
theorem rounded : Rounded := rounded_holds
theorem figures : Figures := figures_holds
theorem noWrap : NoWrap := noWrap_holds
theorem integers : Integers := integers_holds
theorem reals : Reals := reals_holds
theorem sound : Sound := sound_holds
theorem confined : Confined := confined_holds
theorem bracket : Bracket := bracket_holds
theorem extremes : Extremes := extremes_holds
theorem cheaters : Cheaters := cheaters_holds

end Pingo.Relation
