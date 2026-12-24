-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::bytes::ROOM]
    Source: 'nunatak-stateless/src/bytes.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.bytes.ROOM : Std.Usize := 256#usize

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Code}::new]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Code.new : Result bytes.Code := do
  let v := alloc.vec.Vec.with_capacity Std.U8 bytes.ROOM
  ok { bytes := v }

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Code}::with_room]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Code.with_room (n : Std.Usize) : Result bytes.Code := do
  let v := alloc.vec.Vec.with_capacity Std.U8 n
  ok { bytes := v }

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Code}::number]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Code.number
  (self : bytes.Code) (x : Std.U32) : Result bytes.Code := do
  let v ← code.number self.bytes x
  ok { bytes := v }

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Code}::fixed]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Code.fixed
  (self : bytes.Code) (data : Slice Std.U8) : Result bytes.Code := do
  let v ← code.fixed self.bytes data
  ok { bytes := v }

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Code}::string]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Code.string
  (self : bytes.Code) (data : Slice Std.U8) : Result bytes.Code := do
  let v ← code.string self.bytes data
  ok { bytes := v }

/-- [nunatak_stateless::bytes::{impl core::default::Default for nunatak_stateless::bytes::Code}::default]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Code.Insts.CoreDefaultDefault.default : Result bytes.Code := do
  bytes.Code.new

/-- Trait implementation: [nunatak_stateless::bytes::{impl core::default::Default for nunatak_stateless::bytes::Code}]
    Source: 'nunatak-stateless/src/bytes.rs' -/
@[reducible]
def _root_.nunatak_stateless.bytes.Code.Insts.CoreDefaultDefault : core.default.Default bytes.Code := {
  default := bytes.Code.Insts.CoreDefaultDefault.default
}

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::new]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.new (bytes1 : Slice Std.U8) : Result bytes.Reader := do
  ok { bytes := bytes1, «at» := 0#usize }

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::take]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.take
  (self : bytes.Reader) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × bytes.Reader)
  := do
  let (r, i) ← link.read self.bytes self.at n
  ok (r, { self with «at» := i })

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::byte]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.byte
  (self : bytes.Reader) :
  Result ((core.result.Result Std.U8 Abort) × bytes.Reader)
  := do
  let (r, i) ← link.read_byte self.bytes self.at
  ok (r, { self with «at» := i })

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::number]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.number
  (self : bytes.Reader) :
  Result ((core.result.Result Std.U32 Abort) × bytes.Reader)
  := do
  let (r, i) ← link.read_u32 self.bytes self.at
  ok (r, { self with «at» := i })

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::string]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.string
  (self : bytes.Reader) (cap : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × bytes.Reader)
  := do
  let (r, i) ← link.read_string self.bytes self.at cap
  ok (r, { self with «at» := i })

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::key]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.key
  (self : bytes.Reader) :
  Result ((core.result.Result (Array Std.U8 32#usize) Abort) × bytes.Reader)
  := do
  let (r, i) ← link.read_key self.bytes self.at
  ok (r, { self with «at» := i })

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::view]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.view
  (self : bytes.Reader) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) × bytes.Reader)
  := do
  let (r, i) ← link.read_view self.bytes self.at
  ok (r, { self with «at» := i })

/-- [nunatak_stateless::bytes::{nunatak_stateless::bytes::Reader<'a>}::done]:
    Source: 'nunatak-stateless/src/bytes.rs' -/
def _root_.nunatak_stateless.bytes.Reader.done (self : bytes.Reader) : Result Bool := do
  let i := Slice.len self.bytes
  ok (self.at = i)

end nunatak_stateless
