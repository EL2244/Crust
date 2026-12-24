import Aggregate.Outer.Proof.ClaimFold.Stack

namespace Aggregate.Iop.ClaimFold

theorem many_all :
    GammaStmt ∧ CubeStmt ∧ RoundStmt ∧ LastStmt ∧ ApartStmt ∧ FoldStmt ∧ CompleteStmt ∧
      ManyStmt ∧ FigureStmt :=
  ⟨many_gamma, many_cube, many_round, many_last, many_apart, many_fold, many_complete,
    many_many, many_figure⟩

end Aggregate.Iop.ClaimFold
