-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Suite
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::params::row]: loop body 0:
    Source: 'nilas/src/params.rs' -/
@[rust_loop_body]
def _root_.nilas.params.row_loop.body
  (t : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i1 ← i + 1#usize
  let s ← lift (Array.to_slice suite.ROWS)
  let i2 := Slice.len s
  if i1 < i2
  then
    let r ← Array.index_usize suite.ROWS i
    if r.t_max < t
    then let i3 ← i + 1#usize
         ok (cont i3)
    else ok (done i)
  else ok (done i)

/-- [nilas::params::row]: loop 0:
    Source: 'nilas/src/params.rs' -/
@[rust_loop]
def _root_.nilas.params.row_loop (t : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  loop
    (fun i1 => params.row_loop.body t i1)
    i

/-- [nilas::params::row]:
    Source: 'nilas/src/params.rs' -/
def _root_.nilas.params.row (t : Std.Usize) : Result params.Row := do
  let i ← params.row_loop t 0#usize
  Array.index_usize suite.ROWS i

/-- [nilas::params::{impl core::clone::Clone for nilas::params::Row}::clone]:
    Source: 'nilas/src/params.rs' -/
def _root_.nilas.params.Row.Insts.CoreCloneClone.clone
  (self : params.Row) : Result params.Row := do
  ok self

/-- Trait implementation: [nilas::params::{impl core::clone::Clone for nilas::params::Row}]
    Source: 'nilas/src/params.rs' -/
@[reducible]
def _root_.nilas.params.Row.Insts.CoreCloneClone : core.clone.Clone params.Row := {
  clone := params.Row.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nilas::params::{impl core::marker::Copy for nilas::params::Row}]
    Source: 'nilas/src/params.rs' -/
@[reducible]
def _root_.nilas.params.Row.Insts.CoreMarkerCopy : core.marker.Copy params.Row := {
  cloneInst := params.Row.Insts.CoreCloneClone
}

/-- [nilas::params::{impl core::fmt::Debug for nilas::params::Row}::fmt]:
    Source: 'nilas/src/params.rs' -/
def _root_.nilas.params.Row.Insts.CoreFmtDebug.fmt
  (self : params.Row) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.t_max
  let dyn1 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 6#usize core.fmt.DebugI32) self.s1
  let dyn2 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 6#usize core.fmt.DebugI32) self.s2
  let dyn3 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 6#usize core.fmt.DebugI32) self.y1
  let dyn4 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 6#usize core.fmt.DebugI32) self.y2
  let dyn5 := Dyn.mk _ core.fmt.DebugU32 self.w_bits
  let dyn6 := Dyn.mk _ core.fmt.DebugU32 self.z_bits
  let dyn7 := Dyn.mk _ core.fmt.DebugU32 self.budget
  let dyn8 := Dyn.mk _ core.fmt.DebugU32 self.cap
  let dyn9 := Dyn.mk _ core.fmt.DebugU32 self.radius
  let dyn10 := Dyn.mk _ core.fmt.DebugU32 self.z_sup
  let dyn11 := Dyn.mk _ core.fmt.DebugU32 self.z_poly
  let dyn12 := Dyn.mk _ core.fmt.DebugU32 self.e_sup
  let dyn13 := Dyn.mk _ core.fmt.DebugU32 self.e_norm
  let dyn14 := Dyn.mk _ core.fmt.DebugU32 self.v0
  let dyn15 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU32) self.vs
  let values :=
    Array.to_slice
      (Array.make 16#usize [
        dyn, dyn1, dyn2, dyn3, dyn4, dyn5, dyn6, dyn7, dyn8, dyn9, dyn10,
        dyn11, dyn12, dyn13, dyn14, dyn15
        ])
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        Rust.toStr "t_max", Rust.toStr "s1", Rust.toStr "s2", Rust.toStr "y1", Rust.toStr "y2", Rust.toStr
        "w_bits", Rust.toStr "z_bits", Rust.toStr "budget", Rust.toStr "cap", Rust.toStr "radius",
        Rust.toStr "z_sup", Rust.toStr "z_poly", Rust.toStr "e_sup", Rust.toStr "e_norm", Rust.toStr
        "v0", Rust.toStr "vs"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Row") s values

/-- Trait implementation: [nilas::params::{impl core::fmt::Debug for nilas::params::Row}]
    Source: 'nilas/src/params.rs' -/
@[reducible]
def _root_.nilas.params.Row.Insts.CoreFmtDebug : core.fmt.Debug params.Row := {
  fmt := params.Row.Insts.CoreFmtDebug.fmt
}

end nilas
