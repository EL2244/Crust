-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeProof.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

/-- [glaze_proof::hash::Tree]
    Source: 'glaze/proof/src/hash.rs' -/
structure hash.Tree where
  levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [glaze_proof::pack::Writer]
    Source: 'glaze/proof/src/pack.rs' -/
structure pack.Writer where
  out : alloc.vec.Vec Std.U8
  acc : Std.U128
  held : Std.U32

/-- [glaze_proof::pcs::Nodes]
    Source: 'glaze/proof/src/pcs.rs' -/
@[discriminant isize]
inductive pcs.Nodes where
| Whole : hash.Tree → pcs.Nodes
| Cap : alloc.vec.Vec (Array Std.U8 64#usize) → pcs.Nodes

/-- [glaze_proof::pcs::Batch]
    Source: 'glaze/proof/src/pcs.rs' -/
structure pcs.Batch where
  matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp)
  extra : alloc.vec.Vec (alloc.vec.Vec field.Fp)
  polys : alloc.vec.Vec (alloc.vec.Vec field.Fp)
  table : alloc.vec.Vec field.Fp
  salts : alloc.vec.Vec Std.U8
  tree : pcs.Nodes
  root : Array Std.U8 64#usize
  test : alloc.vec.Vec field.Fp

/-- [glaze_proof::pcs::commit::{closure}]
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_proof.pcs.commit.closure := pcs.Shape

/-- [glaze_proof::proof::BlockState]
    Source: 'glaze/proof/src/proof.rs' -/
structure proof.BlockState where
  mask : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  batch : pcs.Batch
  digest : Array Std.U8 64#usize

end glaze_proof
