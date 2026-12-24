import Sylvanite.Spec.Math.Quantum.ViaCores
import Sylvanite.Spec.Lemmas.Math.Quantum.SearchMore
/-! The quantum model of a setting: the random oracle on strings, asked by strings and by typed queries. -/
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum Seeding Bridge Nizk
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (M : Reg Bytes)

/-- The quantum random oracle on strings, asked by strings and by typed queries. -/
noncomputable abbrev Setting.qmodel : Model (TQ C N) (TR C N) := qromT T.β M

end Sylvanite.Final
