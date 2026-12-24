-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
import Rust.GlazeJoinedSign.Funs.Blocks
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::late::serves]:
    Source: 'glaze/joined/src/late.rs' -/
def _root_.glaze_joined.late.serves (g : keys.Group) : Result Bool := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  ok (gp.row.form.kind = form.LATE)

/-- [glaze_joined::late::root_bytes]:
    Source: 'glaze/joined/src/late.rs' -/
def _root_.glaze_joined.late.root_bytes (g : keys.Group) : Result Std.Usize := do
  let b ← late.serves g
  if b
  then
    let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    ok gp.follows.numbers.layout.block.digest
  else ok 0#usize

/-- [glaze_joined::late::SALT]
    Source: 'glaze/joined/src/late.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.late.SALT : Std.Usize := 64#usize

/-- [glaze_joined::late::turn]:
    Source: 'glaze/joined/src/late.rs' -/
def _root_.glaze_joined.late.turn
  (g : keys.Group) (b : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let b1 ← late.serves g
  if b1
  then
    let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let i ← b * gp.row.core.per_block
    i + k
  else ok b

/-- [glaze_joined::late::path_bytes]:
    Source: 'glaze/joined/src/late.rs' -/
def _root_.glaze_joined.late.path_bytes (g : keys.Group) : Result Std.Usize := do
  let b ← late.serves g
  if b
  then
    let i ← late.root_bytes g
    let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let i1 ← blocks.depth gp.row.core.per_block
    let i2 ← i * i1
    late.SALT + i2
  else ok 0#usize

/-- [glaze_joined::late::{glaze_joined::late::Radii}::new]:
    Source: 'glaze/joined/src/late.rs' -/
def _root_.glaze_joined.late.Radii.new (count : Std.Usize) : Result late.Radii := do
  let v := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) count
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) count
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v1
  ok { salts := z, leaves := z1 }

end glaze_joined
