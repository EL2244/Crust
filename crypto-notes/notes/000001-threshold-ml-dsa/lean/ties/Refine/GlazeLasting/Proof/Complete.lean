import Refine.GlazeLasting.Proof.Relation
import Refine.GlazeLasting.Proof.Relation.Completes
import Refine.GlazeLasting.Proof.Relation.TossedCompletes
import Refine.GlazeLasting.Proof.Relation.Joins
/-! # Honest proofs on a merged block are accepted -/
namespace Refine.GlazeLasting.Relation

theorem complete : Complete := ⟨Prover.completes, Prover.tossedCompletes⟩

end Refine.GlazeLasting.Relation
