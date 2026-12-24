-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OgiveHash.Types
import Rust.OgiveHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive_hash

variable [X : Ext]

/-- [ogive::frame::{ogive::frame::Framed}::new]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive_hash.frame.Framed.new
  (form : Slice Std.U8) (tag : Slice Std.U8) : Result frame.Framed := do
  let head := Array.repeat 64#usize 0#u8
  let i := Slice.len form
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) head
      { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s form
  let head1 := index_mut_back s1
  let i1 := Slice.len form
  let i2 := Slice.len form
  let i3 := Slice.len tag
  let i4 ← i2 + i3
  let (s2, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) head1
      { start := i1, «end» := i4 }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 tag
  let x ← mldsa.keccak.Xof.shake256
  let head2 := index_mut_back1 s3
  let s4 ← lift (Array.to_slice head2)
  let x1 ← mldsa.keccak.Xof.with x s4
  ok { sponge := x1 }

/-- [ogive::frame::{ogive::frame::Framed}::part]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive_hash.frame.Framed.part
  (self : frame.Framed) (x : Slice Std.U8) : Result frame.Framed := do
  let i := Slice.len x
  let i1 ← lift (UScalar.cast .U64 i)
  let a ← lift (core.num.U64.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb self.sponge s
  let x2 ← mldsa.keccak.Xof.absorb x1 x
  ok { sponge := x2 }

/-- [ogive::frame::{ogive::frame::Framed}::open]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive_hash.frame.Framed.open (self : frame.Framed) : Result mldsa.keccak.Stream := do
  mldsa.keccak.Xof.finish self.sponge

end ogive_hash
