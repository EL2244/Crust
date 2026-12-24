-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

/-- The calls that leave the translated code. -/
class Ext where
  /-- glaze_proof::proof::block_commit -/
  proof_block_commit : params.Params → Slice Std.U8 → Array Std.U8 32#usize → Array Std.I32 128#usize → Result (core.result.Result (Array Std.U8 64#usize) proof.Fail)
  /-- glaze_proof::proof::leaf -/
  proof_leaf : params.Params → Slice Std.U8 → Array Std.U8 32#usize → relation.Pre → Result (core.result.Result (alloc.vec.Vec field.Fp) proof.Fail)
  /-- glaze_proof::proof::prove -/
  proof_prove : params.Params → relation.Statement → relation.Pre → Std.U32 → Array Std.U8 32#usize → Array Std.U8 32#usize → Result (core.result.Result (alloc.vec.Vec Std.U8) proof.Fail)

variable [X : Ext]

def _root_.glaze_proof.proof.block_commit := @X.proof_block_commit

def _root_.glaze_proof.proof.leaf := @X.proof_leaf

def _root_.glaze_proof.proof.prove := @X.proof_prove

end glaze_proof
