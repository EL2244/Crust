-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::wiped::{impl core::ops::drop::Drop for nunatak_stateless::wiped::Words}::drop]:
    Source: 'nunatak-stateless/src/wiped.rs' -/
def _root_.nunatak_stateless.wiped.Words.Insts.CoreOpsDropDrop.drop
  (self : wiped.Words) : Result wiped.Words := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self
  ok v

/-- [nunatak_stateless::wiped::{impl core::ops::drop::Drop for nunatak_stateless::wiped::Bytes}::drop]:
    Source: 'nunatak-stateless/src/wiped.rs' -/
def _root_.nunatak_stateless.wiped.Bytes.Insts.CoreOpsDropDrop.drop
  (self : wiped.Bytes) : Result wiped.Bytes := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self
  ok v

/-- [nunatak_stateless::wiped::{impl core::ops::drop::Drop for nunatak_stateless::wiped::Values}::drop]:
    Source: 'nunatak-stateless/src/wiped.rs' -/
def _root_.nunatak_stateless.wiped.Values.Insts.CoreOpsDropDrop.drop
  (self : wiped.Values) : Result wiped.Values := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self
  ok v

/-- Trait implementation: [nunatak_stateless::wiped::{impl core::ops::drop::Drop for nunatak_stateless::wiped::Bytes}]
    Source: 'nunatak-stateless/src/wiped.rs' -/
@[reducible]
def _root_.nunatak_stateless.wiped.Bytes.Insts.CoreOpsDropDrop : core.ops.drop.Drop wiped.Bytes := {
  drop := wiped.Bytes.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak_stateless::wiped::{impl core::ops::drop::Drop for nunatak_stateless::wiped::Values}]
    Source: 'nunatak-stateless/src/wiped.rs' -/
@[reducible]
def _root_.nunatak_stateless.wiped.Values.Insts.CoreOpsDropDrop : core.ops.drop.Drop wiped.Values := {
  drop := wiped.Values.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak_stateless::wiped::{impl core::ops::drop::Drop for nunatak_stateless::wiped::Words}]
    Source: 'nunatak-stateless/src/wiped.rs' -/
@[reducible]
def _root_.nunatak_stateless.wiped.Words.Insts.CoreOpsDropDrop : core.ops.drop.Drop wiped.Words := {
  drop := wiped.Words.Insts.CoreOpsDropDrop.drop
}

end nunatak_stateless
