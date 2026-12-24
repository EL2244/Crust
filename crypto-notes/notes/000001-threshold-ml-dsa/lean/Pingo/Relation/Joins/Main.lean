import Pingo.Relation.Proof.Joins

/-! # Pingo: the joins of the relation, top theorems -/
namespace Pingo.Relation

theorem folds : Folds := folds_holds
theorem quantiles : Quantiles := quantiles_holds
theorem formula : Formula := formula_holds
theorem total' : Total := total_holds
theorem windowed : Windowed := windowed_holds

end Pingo.Relation
