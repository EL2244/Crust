import Aggregate.Circuit.Proof.Fidelity.FoldCells
import Aggregate.Circuit.Proof.Fidelity.FoldRows
import Aggregate.Circuit.Proof.Fidelity.Transcript

namespace Aggregate.Iop.Fidelity.Fold

theorem fold_all : RowsStmt ∧ StepsStmt ∧ CellsStmt ∧ ParseStmt :=
  ⟨fold_rows fun _ _ _ _ _ _ _ => Transcript.steps, fold_steps, fold_cells, fold_parse⟩

end Aggregate.Iop.Fidelity.Fold
