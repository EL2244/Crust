import Aggregate.Circuit.Proof.Fidelity.VerifierCount
import Aggregate.Circuit.Proof.Fidelity.VerifierForces
import Aggregate.Circuit.Proof.Fidelity.VerifierFront
import Aggregate.Circuit.Proof.Fidelity.VerifierJoin
import Aggregate.Circuit.Proof.Fidelity.VerifierOracle
import Aggregate.Circuit.Proof.Fidelity.VerifierQuery
import Aggregate.Circuit.Proof.Fidelity.VerifierStack

namespace Aggregate.Iop.Fidelity.Top

theorem inner_sound : InnerStmt := by
  intro R _ _ X φ lb σ P G p Y c Z salt rd each sm sl sb so Cz key lanes digest com bitmap T F A S W
  refine inner_of lanes digest com bitmap T ?_ A S W ⟨frontAOk T A, queryDrawsOk T F A, registryOk T,
    oracleOk T F A, openingsOk T F A, countedOk T F A, regionOk F A, stackOk A⟩
  rw [A.front.1, A.front.2.2.1]
  have h := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> rw [h] <;> decide

theorem inner_forces : ForcesStmt := forces_of inner_sound

end Aggregate.Iop.Fidelity.Top
