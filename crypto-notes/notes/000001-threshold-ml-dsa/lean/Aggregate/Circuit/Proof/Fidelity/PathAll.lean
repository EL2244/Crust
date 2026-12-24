import Aggregate.Circuit.Proof.Fidelity.PathPos
import Aggregate.Circuit.Proof.Fidelity.PathQuery
import Aggregate.Circuit.Proof.Fidelity.PathRound
import Aggregate.Circuit.Proof.Fidelity.Transcript

namespace Aggregate.Iop.Fidelity.Paths

theorem path_sound : PathStmt := fun K R _ _ _ X _ σ L S =>
  let h := Transcript.rows_force K R X σ
  ⟨round_claims h.1, path_claims h.2.2 L, index_claims L S, query_claim h.2.2 L (index_claims L S)⟩

theorem path_all : PathStmt ∧ PosStmt := ⟨path_sound, pos_all⟩

end Aggregate.Iop.Fidelity.Paths
