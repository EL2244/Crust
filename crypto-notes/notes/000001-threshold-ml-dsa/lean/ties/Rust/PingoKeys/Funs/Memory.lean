-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoKeys.Types
import Rust.PingoKeys.Models
import Rust.Std.Extra.TryReserve
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::memory::space]:
    Source: 'glaze/shared/src/memory.rs' -/
def _root_.pingo.memory.space
  (T : Type) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec T) Abort)
  := do
  let (r, out) ←
    alloc.vec.Vec.try_reserve_exact Global (alloc.vec.Vec.new T) count
  let b ← core.result.Result.is_ok r
  if b
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err Abort.Own)

/-- [pingo::memory::zeros]:
    Source: 'glaze/shared/src/memory.rs' -/
def _root_.pingo.memory.zeros
  {T : Type} (corecloneCloneInst : core.clone.Clone T) (count : Std.Usize)
  (zero : T) :
  Result (core.result.Result (alloc.vec.Vec T) Abort)
  := do
  let r ← memory.space T count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let val1 ← alloc.vec.Vec.resize corecloneCloneInst val count zero
    ok (core.result.Result.Ok val1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec T) (core.convert.FromSame Abort) residual

/-- [pingo::memory::room]:
    Source: 'glaze/shared/src/memory.rs' -/
def _root_.pingo.memory.room
  {T : Type} (corecloneCloneInst : core.clone.Clone T) (zeroizeZeroizeInst :
  zeroize.Zeroize T) (count : Std.Usize) (zero : T) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec T)) Abort)
  := do
  let r ← memory.zeros corecloneCloneInst count zero
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        zeroizeZeroizeInst) val
    ok (core.result.Result.Ok z)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec T)) (core.convert.FromSame Abort)
      residual

/-- [pingo::memory::copy]:
    Source: 'glaze/shared/src/memory.rs' -/
def _root_.pingo.memory.copy
  (x : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len x
  let r ← memory.space Std.U8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let val1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val x
    ok (core.result.Result.Ok val1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

end pingo
