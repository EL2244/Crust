import Aggregate.Outer.Proof.Fold.Few
import Aggregate.Outer.Proof.Fold.Fold
import Aggregate.Outer.Proof.Fold.List
import Aggregate.Outer.Proof.Fold.Near

namespace Aggregate.Iop

theorem fold_all :
    FoldLineStmt ∧ FoldFewStmt ∧ FoldNearStmt ∧ FoldFarStmt ∧ FoldFoldStmt ∧ FoldListStmt :=
  ⟨fold_line, fold_few, fold_near, fold_far, fold_fold, fold_list⟩

end Aggregate.Iop
