import Sylvanite.Spec.Math.Quantum.Via
import Sylvanite.Spec.Math.Quantum.Seeds
import Sylvanite.Spec.Math.Quantum.ClientDefs
import Sylvanite.Spec.Math.Final.Setting
/-!
The quantum random oracle on strings with typed queries read from it, and the model over independent oracles given by
the translation.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum Seeding Bridge Scheme Privacy Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (M : Reg Bytes)

noncomputable instance : DecidableEq ((C.seeding N).Q ⊕ Bytes) := Classical.decEq _

/-- One quantum random oracle on strings; typed queries are read from it and count one each. -/
noncomputable abbrev qromT : Model (TQ C N) (TR C N) := (qrom (RB Bytes Block) M).via β.lower

/-- The translation to independent oracles, and its model. -/
noncomputable abbrev apart := β.toLocal.inr (RB Bytes Block)
noncomputable abbrev qromI : Model (TQ C N) (TR C N) := qrom (TR C N) ((apart β).reg M)

end Sylvanite.Final
