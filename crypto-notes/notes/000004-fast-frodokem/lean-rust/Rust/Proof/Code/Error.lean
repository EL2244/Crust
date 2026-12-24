import Rust.Proof.Steps

/-! The functions of error meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

@[step] theorem error.BadKeyError.new_spec (reason : Str)  :
    fastfrodo.error.BadKeyError.new reason ⦃ r =>
      True ⦄ := by
  simp [fastfrodo.error.BadKeyError.new]

end FrodoAsm.Verus.Kem
