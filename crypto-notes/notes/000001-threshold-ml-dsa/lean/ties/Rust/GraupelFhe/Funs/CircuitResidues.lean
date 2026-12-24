-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::circuit::residues::SEED_ROWS]
    Source: 'graupel/fhe/src/circuit/residues.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.circuit.residues.SEED_ROWS : Std.Usize := 3#usize

/-- [graupel_fhe::circuit::residues::ROTATIONS]
    Source: 'graupel/fhe/src/circuit/residues.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.circuit.residues.ROTATIONS : Std.Usize := 16#usize

/-- [graupel_fhe::circuit::residues::DERIVED_ROWS]
    Source: 'graupel/fhe/src/circuit/residues.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.circuit.residues.DERIVED_ROWS : Result Std.Usize :=
  circuit.residues.SEED_ROWS * circuit.residues.ROTATIONS

/-- [graupel_fhe::circuit::residues::STEPS]
    Source: 'graupel/fhe/src/circuit/residues.rs' -/
@[global_simps, irreducible] def _root_.graupel_fhe.circuit.residues.STEPS : Std.Usize := 8#usize

/-- [graupel_fhe::circuit::residues::OUTPUTS]
    Source: 'graupel/fhe/src/circuit/residues.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.circuit.residues.OUTPUTS : Std.Usize := 8#usize

end graupel_fhe
