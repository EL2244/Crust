import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Lemmas.Math.Final.Core
/-! Decidable equality, finiteness and non-emptiness instances for the queries `TQ` and their answers `TR`. -/
open ENNReal
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
noncomputable instance : DecidableEq (TQ C N) := Classical.decEq _
noncomputable instance (q : TQ C N) : Fintype (TR C N q) := by cases q <;> infer_instance
instance (q : TQ C N) : Nonempty (TR C N q) := by cases q <;> infer_instance

end Sylvanite.Final
