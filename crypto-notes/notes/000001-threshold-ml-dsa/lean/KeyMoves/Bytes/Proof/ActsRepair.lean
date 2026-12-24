import KeyMoves.Bytes.Proof.RepairFile
import KeyMoves.Bytes.Proof.RepairCells
import KeyMoves.Bytes.Proof.RepairAnswer

/-! # Bytes and symbols: repair -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem step_answer (p q) : X.StepOk C i (.answer p q) := step_answer' p q
theorem step_file (p n a) : X.StepOk C i (.file p n a) := step_file' p n a
theorem step_testCell (p s Q j) : X.StepOk C i (.testCell p s Q j) := step_testCell' p s Q j
theorem step_mend (p s Q Q') : X.StepOk C i (.mend p s Q Q') := step_mend' p s Q Q'

end KeyMoves.Bytes
