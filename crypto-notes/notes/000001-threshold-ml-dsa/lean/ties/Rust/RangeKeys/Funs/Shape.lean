-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::wire::equal]: loop body 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.equal_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [range_keys::wire::equal]: loop 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => wire.equal_loop.body a b iter1 differ1)
    (iter, differ)

/-- [range_keys::wire::equal]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.equal (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let differ ← wire.equal_loop { start := 0#usize, «end» := i2 } a b 0#u8
    ext.open (differ = 0#u8)

/-- [range_keys::shape::{range_keys::shape::Group}::rho]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.rho (self : shape.Group) : Result (Array Std.U8 32#usize) := do
  ok self.basis.rho

/-- [range_keys::wire::packed]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.packed (n : Std.Usize) : Result Std.Usize := do
  let i ← 23#usize * n
  let i1 ← i + 7#usize
  i1 / 8#usize

/-- [range_keys::wire::get_values]: loop body 1:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.get_values_loop0_loop0.body
  (bytes : Slice Std.U8) (held : Std.U64) (bits : Std.I32) («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.I32 × Std.Usize) (Std.U64 × Std.I32 ×
    Std.Usize))
  := do
  if bits < 23#i32
  then
    let i ← Slice.index_usize bytes «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< bits
    let held1 ← lift (held ||| i2)
    let at1 ← «at» + 1#usize
    let bits1 ← bits + 8#i32
    ok (cont (held1, bits1, at1))
  else ok (done (held, bits, «at»))

/-- [range_keys::wire::get_values]: loop 1:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.get_values_loop0_loop0
  (bytes : Slice Std.U8) (held : Std.U64) (bits : Std.I32) («at» : Std.Usize) :
  Result (Std.U64 × Std.I32 × Std.Usize)
  := do
  loop
    (fun (held1, bits1, at1) => wire.get_values_loop0_loop0.body bytes held1
      bits1 at1)
    (held, bits, «at»)

/-- [range_keys::wire::get_values]: loop body 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.get_values_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) (held : Std.U64) (bits : Std.I32)
  («at» : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U64 × Std.I32 × Std.Usize × Bool) ((alloc.vec.Vec Std.U32) ×
    Std.U64 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, held, good))
  | some _ =>
    let (held1, bits1, at1) ← wire.get_values_loop0_loop0 bytes held bits «at»
    let i ← lift (held1 &&& 8388607#u64)
    let value ← lift (UScalar.cast .U32 i)
    let good1 ← if value >= mldsa.ring.Q
                then ok false
                else ok good
    let values1 ← alloc.vec.Vec.push values value
    let held2 ← held1 >>> 23#i32
    let bits2 ← bits1 - 23#i32
    ok (cont (iter1, values1, held2, bits2, at1, good1))

/-- [range_keys::wire::get_values]: loop 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.get_values_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (values : alloc.vec.Vec Std.U32) (held : Std.U64) (bits : Std.I32)
  («at» : Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Std.U64 × Bool)
  := do
  loop
    (fun (iter1, values1, held1, bits1, at1, good1) =>
      wire.get_values_loop0.body bytes iter1 values1 held1 bits1 at1 good1)
    (iter, values, held, bits, «at», good)

/-- [range_keys::wire::get_values]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.get_values
  (bytes : Slice Std.U8) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let i := Slice.len bytes
  let i1 ← wire.packed n
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let values := alloc.vec.Vec.with_capacity Std.U32 n
    let (values1, held, good) ←
      wire.get_values_loop0 { start := 0#usize, «end» := n } bytes values 0#u64
        0#i32 0#usize true
    if good
    then
      if held = 0#u64
      then ok (core.result.Result.Ok values1)
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [range_keys::shape::TAG_LEN]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.TAG_LEN : Std.Usize := 32#usize

/-- [range_keys::shape::EK_LEN]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.EK_LEN : Std.Usize := 1568#usize

/-- [range_keys::label::chain]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.chain
  (a : Slice Std.U8) (b : Slice Std.U8) (c : Slice Std.U8) (d : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let i3 := Slice.len c
  let i4 ← i2 + i3
  let i5 := Slice.len d
  let i6 ← i4 + i5
  let out := alloc.vec.Vec.with_capacity Std.U8 i6
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 c
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 d

/-- [range_keys::label::digest]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.digest
  (label1 : Slice Std.U8) (input : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let bytes ← nilas.hash.g label1 input 64#usize
  let s := alloc.vec.Vec.deref bytes
  let out ← nilas.commit.digest_from s 0#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  ok out

/-- [range_keys::label::join]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.join
  (sid : Array Std.U8 64#usize) (party : Std.U8) (keys : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 106#u8, 111#u8, 105#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ party ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 s2 keys s3
  let s4 := alloc.vec.Vec.deref v
  label.digest s s4

/-- [range_keys::label::key]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.key (ek : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 101#u8, 107#u8
        ]))
  label.digest s ek

/-- [range_keys::shape::DEGREE_TESTS]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.DEGREE_TESTS : Std.Usize := 8#usize

/-- [range_keys::shape::{range_keys::shape::Group}::header_len]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.header_len (self : shape.Group) : Result Std.Usize := do
  let i ← 64#usize * self.n
  let i1 ← 128#usize + i
  let i2 ← self.f + 1#usize
  let i3 ← shape.DEGREE_TESTS * i2
  let i4 ← wire.packed i3
  i1 + i4

/-- [range_keys::shape::ONCE_LEN]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.ONCE_LEN : Std.Usize := 2592#usize

/-- [range_keys::shape::SEAL_LEN]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.shape.SEAL_LEN : Result Std.Usize := shape.ONCE_LEN + 4627#usize

/-- [range_keys::shape::{range_keys::shape::Shape}::key_lots]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.key_lots (self : shape.Shape) : Result Std.Usize := do
  1#usize + self.spare_keys

/-- [range_keys::shape::KEY_BODY_LEN]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.shape.KEY_BODY_LEN : Result Std.Usize :=
  nilas.vector.packed_len nilas.suite.K nilas.vector.Q_BITS

/-- [range_keys::shape::{range_keys::shape::Group}::nonce_body_len]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.nonce_body_len (self : shape.Group) : Result Std.Usize := do
  nilas.vector.packed_len nilas.suite.K self.row.w_bits

/-- [range_keys::shape::{range_keys::shape::Shape}::body_at]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.body_at
  (self : shape.Shape) (group : shape.Group) (a : Std.Usize) :
  Result Std.Usize
  := do
  let i ← shape.Shape.key_lots self
  if a < i
  then let i1 ← shape.KEY_BODY_LEN
       i1 * a
  else
    let i1 ← shape.Shape.key_lots self
    let i2 ← shape.KEY_BODY_LEN
    let i3 ← i2 * i1
    let i4 ← shape.Group.nonce_body_len group
    let i5 ← shape.Shape.key_lots self
    let i6 ← a - i5
    let i7 ← i4 * i6
    i3 + i7

/-- [range_keys::shape::{range_keys::shape::Shape}::kept]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.kept
  (self : shape.Shape) (group : shape.Group) : Result Std.Usize := do
  let i ← group.f + 1#usize
  let i1 ← self.nonces * i
  let i2 ← i1 + group.n
  let i3 ← i2 - 1#usize
  i3 / group.n

/-- [range_keys::shape::{range_keys::shape::Shape}::lots]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.lots
  (self : shape.Shape) (group : shape.Group) : Result Std.Usize := do
  let i ← shape.Shape.key_lots self
  let i1 ← shape.Shape.kept self group
  let i2 ← i + i1
  i2 + self.spare_nonces

/-- [range_keys::label::leaf]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.leaf
  (key : Slice Std.U8) (parcel : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain key parcel s1 s2
  let s3 := alloc.vec.Vec.deref v
  label.digest s s3

/-- [range_keys::shape::{range_keys::shape::Shape}::fits]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.fits
  (self : shape.Shape) (group : shape.Group) : Result Bool := do
  if self.nonces >= 1#usize
  then
    let i ← lift (UScalar.cast .Usize group.row.cap)
    if self.nonces <= i
    then
      if self.spare_nonces < 1024#usize
      then ok (self.spare_keys < 1024#usize)
      else ok false
    else ok false
  else ok false

/-- [range_keys::shape::{range_keys::shape::Shape}::encode]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.encode
  (self : shape.Shape) : Result (Array Std.U8 8#usize) := do
  let i ← lift (UScalar.cast .U32 self.nonces)
  let a ← lift (core.num.U32.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U16 self.spare_nonces)
  let b ← lift (core.num.U16.to_le_bytes i1)
  let i2 ← lift (UScalar.cast .U16 self.spare_keys)
  let c ← lift (core.num.U16.to_le_bytes i2)
  let i3 ← Array.index_usize a 0#usize
  let i4 ← Array.index_usize a 1#usize
  let i5 ← Array.index_usize a 2#usize
  let i6 ← Array.index_usize a 3#usize
  let i7 ← Array.index_usize b 0#usize
  let i8 ← Array.index_usize b 1#usize
  let i9 ← Array.index_usize c 0#usize
  let i10 ← Array.index_usize c 1#usize
  ok (Array.make 8#usize [ i3, i4, i5, i6, i7, i8, i9, i10 ])

/-- [range_keys::shape::{range_keys::shape::Group}::quorum]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.quorum (self : shape.Group) : Result Std.Usize := do
  self.n - self.f

/-- [range_keys::shape::put_weights]: loop body 0:
    Source: 'range-keys/src/shape.rs' -/
@[rust_loop_body]
def _root_.range_keys.shape.put_weights_loop.body
  (weights : Array Std.I32 6#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Array.index_usize weights m
    let i1 ← lift (IScalar.hcast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [range_keys::shape::put_weights]: loop 0:
    Source: 'range-keys/src/shape.rs' -/
@[rust_loop]
def _root_.range_keys.shape.put_weights_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (weights : Array Std.I32 6#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => shape.put_weights_loop.body weights iter1 out1)
    (iter, out)

/-- [range_keys::shape::put_weights]:
    Source: 'range-keys/src/shape.rs' -/
@[reducible]
def _root_.range_keys.shape.put_weights
  (out : alloc.vec.Vec Std.U8) (weights : Array Std.I32 6#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  shape.put_weights_loop { start := 0#usize, «end» := 6#usize } out weights

/-- [range_keys::shape::REVISION]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.REVISION : Std.U8 := 1#u8

/-- [range_keys::shape::{range_keys::shape::Group}::rule]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.rule (self : shape.Group) : Result (alloc.vec.Vec Std.U8) := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) shape.REVISION
  let out1 ← shape.put_weights out self.row.s1
  let out2 ← shape.put_weights out1 self.row.s2
  let out3 ← shape.put_weights out2 self.row.y1
  let out4 ← shape.put_weights out3 self.row.y2
  let a ← lift (core.num.U32.to_le_bytes self.row.w_bits)
  let s ← lift (Array.to_slice a)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s
  let a1 ← lift (core.num.U32.to_le_bytes self.row.radius)
  let s1 ← lift (Array.to_slice a1)
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s1
  let a2 ← lift (core.num.U32.to_le_bytes self.row.budget)
  let s2 ← lift (Array.to_slice a2)
  let out7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s2
  let i ← lift (UScalar.cast .U32 nilas.challenge.OFFSETS)
  let a3 ← lift (core.num.U32.to_le_bytes i)
  let s3 ← lift (Array.to_slice a3)
  let out8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out7 s3
  let i1 ← lift (UScalar.cast .U32 nilas.suite.TAU)
  let a4 ← lift (core.num.U32.to_le_bytes i1)
  let s4 ← lift (Array.to_slice a4)
  let out9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out8 s4
  let i2 ← lift (UScalar.cast .U32 nilas.suite.WORST)
  let a5 ← lift (core.num.U32.to_le_bytes i2)
  let s5 ← lift (Array.to_slice a5)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out9 s5

/-- [range_keys::shape::{range_keys::shape::Group}::name]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.name
  (self : shape.Group) : Result (Array Std.U8 96#usize) := do
  let out := Array.repeat 96#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice self.basis.rho)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
      { start := 32#usize }
  let s4 ← lift (Array.to_slice self.list.hash)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [range_keys::label::session]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.session
  (group : Array Std.U8 96#usize) (rule : Slice Std.U8) (shape1 : Slice Std.U8)
  (lives : Slice Std.U8) (terms : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice group)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 rule s2 s3
  let s4 := alloc.vec.Vec.deref v
  let v1 ← label.chain s4 shape1 lives terms
  let s5 := alloc.vec.Vec.deref v1
  label.digest s s5

/-- [range_keys::shape::SEED]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.SEED : Std.Usize := 17#usize

/-- [range_keys::shape::LOT]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.shape.LOT : Result Std.Usize := do
  let i ← 2#usize * shape.SEED
  i + 1280#usize

/-- [range_keys::shape::{range_keys::shape::Shape}::values]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.values
  (self : shape.Shape) (group : shape.Group) : Result Std.Usize := do
  let i ← shape.Shape.lots self group
  let i1 ← shape.LOT
  let i2 ← i1 * i
  i2 + shape.DEGREE_TESTS

/-- [range_keys::shape::{range_keys::shape::Group}::streams]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.streams
  (self : shape.Group) (i : Std.Usize) (l : Std.Usize) : Result Bool := do
  if i > self.n
  then ok false
  else
    if l > self.n
    then ok false
    else
      let i1 ← l + self.n
      let i2 ← i1 - i
      let ahead ← i2 % self.n
      if ahead >= 1#usize
      then ok (ahead <= self.f)
      else ok false

/-- [range_keys::shape::CT_LEN]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.CT_LEN : Std.Usize := 1568#usize

/-- [range_keys::label::bodies]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.bodies (bodies : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 98#u8, 111#u8, 100#u8, 105#u8, 101#u8, 115#u8
        ]))
  label.digest s bodies

/-- [range_keys::label::digests]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.digests (list : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 100#u8, 105#u8, 103#u8, 101#u8, 115#u8, 116#u8, 115#u8
        ]))
  label.digest s list

/-- [range_keys::label::header]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.header
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (header : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 104#u8, 101#u8, 97#u8, 100#u8, 101#u8, 114#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 s2 header s3
  let s4 := alloc.vec.Vec.deref v
  label.digest s s4

/-- [range_keys::label::stream]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.stream
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (receiver : Std.U8)
  (secret : Array Std.U8 32#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ dealer, receiver ]))
  let s2 ← lift (Array.to_slice secret)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← label.chain s s1 s2 s3
  let s4 ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 115#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8
        ]))
  let s5 := alloc.vec.Vec.deref input
  let (_, values) ← hash.g_values s4 s5 0#usize n
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok values

/-- [range_keys::shape::{range_keys::shape::Group}::base]: loop body 0:
    Source: 'range-keys/src/shape.rs' -/
@[rust_loop_body]
def _root_.range_keys.shape.Group.base_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let i2 ← i1 + j
    let i3 ← i2 % i
    let i4 ← i3 + 1#usize
    let i5 ← lift (UScalar.cast .U32 i4)
    let points1 ← alloc.vec.Vec.push points i5
    ok (cont (iter1, points1))

/-- [range_keys::shape::{range_keys::shape::Group}::base]: loop 0:
    Source: 'range-keys/src/shape.rs' -/
@[rust_loop]
def _root_.range_keys.shape.Group.base_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (points : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, points1) => shape.Group.base_loop.body i i1 iter1 points1)
    (iter, points)

/-- [range_keys::shape::{range_keys::shape::Group}::base]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.base
  (self : shape.Group) (i : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let points ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) 0#u32
  shape.Group.base_loop { start := 0#usize, «end» := self.f } self.n i points

/-- [range_keys::label::weights]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.weights
  (core1 : Array Std.U8 64#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 119#u8, 101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice core1)
  let (_, v) ← hash.g_values s s1 0#usize n
  ok v

/-- [range_keys::label::core]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.core
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (front : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 99#u8, 111#u8, 114#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 s2 front s3
  let s4 := alloc.vec.Vec.deref v
  label.digest s s4

/-- [range_keys::label::deal]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.deal
  (sid : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize)
  (dealers : Slice Std.U8) (headers : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice salt)
  let v ← label.chain s1 s2 dealers headers
  let s3 := alloc.vec.Vec.deref v
  label.digest s s3

/-- [range_keys::label::spares]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.spares
  (deal1 : Array Std.U8 64#usize) (dealer : Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 115#u8, 112#u8, 97#u8, 114#u8, 101#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice deal1)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 s2 s3 s4
  let s5 := alloc.vec.Vec.deref v
  let (_, v1) ← hash.g_values s s5 0#usize n
  ok v1

/-- [range_keys::wire::seed_bytes]: loop body 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.seed_bytes_loop.body
  (values : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 51#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    51#usize)) (Array Std.U8 51#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← «at» + j
    let i1 ← Slice.index_usize values i
    let i2 ← 3#usize * j
    let i3 ← lift (UScalar.cast .U8 i1)
    let out1 ← Array.update out i2 i3
    let i4 ← «at» + j
    let i5 ← Slice.index_usize values i4
    let i6 ← i5 >>> 8#i32
    let i7 ← 3#usize * j
    let i8 ← i7 + 1#usize
    let i9 ← lift (UScalar.cast .U8 i6)
    let out2 ← Array.update out1 i8 i9
    let i10 ← «at» + j
    let i11 ← Slice.index_usize values i10
    let i12 ← i11 >>> 16#i32
    let i13 ← 3#usize * j
    let i14 ← i13 + 2#usize
    let i15 ← lift (UScalar.cast .U8 i12)
    let a ← Array.update out2 i14 i15
    ok (cont (iter1, a))

/-- [range_keys::wire::seed_bytes]: loop 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.seed_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  («at» : Std.Usize) (out : Array Std.U8 51#usize) :
  Result (Array Std.U8 51#usize)
  := do
  loop
    (fun (iter1, out1) => wire.seed_bytes_loop.body values «at» iter1 out1)
    (iter, out)

/-- [range_keys::wire::seed_bytes]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.seed_bytes
  (values : Slice Std.U32) («at» : Std.Usize) :
  Result (Array Std.U8 51#usize)
  := do
  let out := Array.repeat 51#usize 0#u8
  wire.seed_bytes_loop { start := 0#usize, «end» := shape.SEED } values «at»
    out

/-- [range_keys::label::COMMIT]
    Source: 'range-keys/src/label.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.label.COMMIT : Array Std.U8 17#usize :=
  Array.make 17#usize [
    114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
    115#u8, 47#u8, 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
    ]

/-- [range_keys::label::commit_nonce]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.commit_nonce
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (lot1 : Std.U16)
  (opening : Array Std.U8 51#usize) (bits : Std.U32) :
  Result ((Array Std.U8 64#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let a ← lift (core.num.U16.to_le_bytes lot1)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice opening)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← label.chain s s1 s2 s3
  let s4 ← lift (Array.to_slice label.COMMIT)
  let s5 := alloc.vec.Vec.deref input
  let out ← nilas.commit.pad_bits s4 sid dealer s5 bits
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [range_keys::label::commit_key]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.commit_key
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (lot1 : Std.U16)
  (opening : Array Std.U8 51#usize) :
  Result ((Array Std.U8 64#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let a ← lift (core.num.U16.to_le_bytes lot1)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice opening)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← label.chain s s1 s2 s3
  let s4 ← lift (Array.to_slice label.COMMIT)
  let s5 := alloc.vec.Vec.deref input
  let out ← nilas.commit.pad_mod_q s4 sid dealer s5
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [range_keys::label::draw]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.draw
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (lot1 : Std.U16)
  (seed : Array Std.U8 51#usize) (one : Array Std.I32 6#usize)
  (two : Array Std.I32 6#usize) :
  Result ((alloc.vec.Vec Std.U32) × (Array (Array Std.I32 256#usize) 5#usize) ×
    (Array (Array Std.I32 256#usize) 6#usize))
  := do
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ dealer ]))
  let a ← lift (core.num.U16.to_le_bytes lot1)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice seed)
  let input ← label.chain s s1 s2 s3
  let first ← nilas.draw.length one nilas.suite.L
  let s4 ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let s5 := alloc.vec.Vec.deref input
  let i ← nilas.draw.length two nilas.suite.K
  let i1 ← first + i
  let (bytes, opening) ← hash.g_values s4 s5 i1 shape.SEED
  let a1 := Array.repeat 256#usize 0#i32
  let x1 := Array.repeat 5#usize a1
  let a2 := Array.repeat 256#usize 0#i32
  let x2 := Array.repeat 6#usize a2
  let s6 := alloc.vec.Vec.deref bytes
  let (s7, to_slice_mut_back) ← lift (Array.to_slice_mut x1)
  let s8 ← nilas.draw.vector s6 0#usize one s7 nilas.suite.L
  let s9 := alloc.vec.Vec.deref bytes
  let (s10, to_slice_mut_back1) ← lift (Array.to_slice_mut x2)
  let s11 ← nilas.draw.vector s9 first two s10 nilas.suite.K
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  let x11 := to_slice_mut_back s8
  let x21 := to_slice_mut_back1 s11
  ok (opening, x11, x21)

/-- [range_keys::shape::SPOT_TESTS]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.SPOT_TESTS : Std.Usize := 2#usize

/-- [range_keys::label::spot]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.spot
  (deal1 : Array Std.U8 64#usize) (dealer : Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 115#u8, 112#u8, 111#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice deal1)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 s2 s3 s4
  let s5 := alloc.vec.Vec.deref v
  let (_, v1) ← hash.g_values s s5 0#usize n
  ok v1

/-- [range_keys::shape::{range_keys::shape::Shape}::usable]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.usable
  (self : shape.Shape) (group : shape.Group) (p : Std.Usize) :
  Result Std.Usize
  := do
  let i ← shape.Shape.kept self group
  let i1 ← p * i
  let i2 ← group.f + 1#usize
  let most ← i1 / i2
  if most < self.nonces
  then ok most
  else ok self.nonces

/-- [range_keys::label::mark]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.mark (sum : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 109#u8, 97#u8, 114#u8, 107#u8
        ]))
  let v ← nilas.hash.g s sum 32#usize
  let s1 := alloc.vec.Vec.deref v
  nilas.commit.salt_from s1 0#usize

/-- [range_keys::shape::{range_keys::shape::Shape}::spares]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.spares (self : shape.Shape) : Result Std.Usize := do
  self.spare_keys + self.spare_nonces

/-- [range_keys::label::coordinator]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.coordinator
  (seed : Array Std.U8 64#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 99#u8, 111#u8, 111#u8, 114#u8, 100#u8, 105#u8, 110#u8,
        97#u8, 116#u8, 111#u8, 114#u8
        ]))
  let s1 ← lift (Array.to_slice seed)
  let (_, v) ← hash.g_values s s1 0#usize n
  ok v

/-- [range_keys::label::plan]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.plan
  (deal1 : Array Std.U8 64#usize) (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 112#u8, 108#u8, 97#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice deal1)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 message s2 s3
  let s4 := alloc.vec.Vec.deref v
  label.digest s s4

/-- [range_keys::shape::SEED_LEN]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.shape.SEED_LEN : Result Std.Usize := 3#usize * shape.SEED

/-- [range_keys::wire::seed_at]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.seed_at
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 51#usize)
  := do
  let out := Array.repeat 51#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← shape.SEED_LEN
  let i1 ← «at» + i
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i1 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [range_keys::wire::seeds_fit]: loop body 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.seeds_fit_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (good : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let i ← 3#usize * j
    let i1 ← Slice.index_usize bytes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 3#usize * j
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize bytes i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← 256#u32 * i6
    let i8 ← i2 + i7
    let i9 ← 3#usize * j
    let i10 ← i9 + 2#usize
    let i11 ← Slice.index_usize bytes i10
    let i12 ← lift (UScalar.cast .U32 i11)
    let i13 ← 65536#u32 * i12
    let i14 ← i8 + i13
    if i14 >= mldsa.ring.Q
    then ok (cont (iter1, false))
    else ok (cont (iter1, good))

/-- [range_keys::wire::seeds_fit]: loop 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.seeds_fit_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) (good : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => wire.seeds_fit_loop.body bytes iter1 good1)
    (iter, good)

/-- [range_keys::wire::seeds_fit]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.seeds_fit (bytes : Slice Std.U8) : Result Bool := do
  let i := Slice.len bytes
  let i1 ← i / 3#usize
  wire.seeds_fit_loop { start := 0#usize, «end» := i1 } bytes true

/-- [range_keys::wire::put_values]: loop body 1:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.put_values_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) (bits : Std.I32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32))
  := do
  if bits >= 8#i32
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let bits1 ← bits - 8#i32
    ok (cont (out1, held1, bits1))
  else ok (done (out, held, bits))

/-- [range_keys::wire::put_values]: loop 1:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.put_values_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) (bits : Std.I32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32)
  := do
  loop
    (fun (out1, held1, bits1) => wire.put_values_loop0_loop0.body out1 held1
      bits1)
    (out, held, bits)

/-- [range_keys::wire::put_values]: loop body 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.put_values_loop0.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) (bits : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.I32) ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, bits))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< bits
    let held1 ← lift (held ||| i3)
    let bits1 ← bits + 23#i32
    let (out1, held2, bits2) ← wire.put_values_loop0_loop0 out held1 bits1
    ok (cont (iter1, out1, held2, bits2))

/-- [range_keys::wire::put_values]: loop 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.put_values_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U32) (held : Std.U64) (bits : Std.I32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32)
  := do
  loop
    (fun (iter1, out1, held1, bits1) => wire.put_values_loop0.body values iter1
      out1 held1 bits1)
    (iter, out, held, bits)

/-- [range_keys::wire::put_values]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.put_values
  (out : alloc.vec.Vec Std.U8) (values : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← i / 8#usize
  let i2 ← 23#usize * i1
  let i3 := Slice.len values
  let i4 ← i3 % 8#usize
  let i5 ← wire.packed i4
  let i6 ← i2 + i5
  let out1 ← alloc.vec.Vec.reserve Global out i6
  let i7 := Slice.len values
  let (out2, held, bits) ←
    wire.put_values_loop0 { start := 0#usize, «end» := i7 } out1 values 0#u64
      0#i32
  if bits > 0#i32
  then let i8 ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out2 i8
  else ok out2

/-- [range_keys::label::tag]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.tag
  (key : Array Std.U8 32#usize) (sender : Std.U8) (receiver : Std.U8)
  (decision : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice key)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ sender, receiver ]))
  let s2 ← lift (Array.to_slice decision)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← label.chain s s1 s2 s3
  let s4 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 116#u8, 97#u8, 103#u8
        ]))
  let s5 := alloc.vec.Vec.deref input
  let out ← nilas.hash.g s4 s5 32#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [range_keys::label::once_seed]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.once_seed
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (list : Array Std.U8 64#usize) (party : Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice lasting)
  let s2 ← lift (Array.to_slice list)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ party ]))
  let input ← label.chain s s1 s2 s3
  let s4 ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 111#u8, 110#u8, 99#u8, 101#u8
        ]))
  let s5 := alloc.vec.Vec.deref input
  let out ← nilas.hash.g s4 s5 32#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [range_keys::label::kem_seed]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.kem_seed
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (party : Std.U8) (dealer : Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice lasting)
  let s2 ← lift (Array.to_slice sid)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ party, dealer ]))
  let input ← label.chain s s1 s2 s3
  let s4 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 107#u8, 101#u8, 109#u8
        ]))
  let s5 := alloc.vec.Vec.deref input
  let out ← label.digest s4 s5
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [range_keys::label::secret_32]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.secret_32
  (label1 : Slice Std.U8) (input : alloc.vec.Vec Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s := alloc.vec.Vec.deref input
  let bytes ← nilas.hash.g label1 s 32#usize
  let s1 := alloc.vec.Vec.deref bytes
  let out ← nilas.commit.salt_from s1 0#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  ok out

/-- [range_keys::label::tag_key]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.tag_key
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (receiver : Std.U8)
  (secret : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 116#u8, 97#u8, 103#u8, 107#u8, 101#u8, 121#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ dealer, receiver ]))
  let s3 ← lift (Array.to_slice secret)
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 s2 s3 s4
  label.secret_32 s v

/-- [range_keys::label::dealer]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.dealer
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (request : Slice Std.U8)
  (n : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice lasting)
  let s2 ← lift (Array.to_slice sid)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ dealer ]))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s3 request s4 s5
  let s6 := alloc.vec.Vec.deref v
  let input ← label.chain s s1 s2 s6
  let s7 ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8, 101#u8, 114#u8
        ]))
  let s8 := alloc.vec.Vec.deref input
  let i ← 32#usize * n
  let out ← hash.g_values s7 s8 i count
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [range_keys::label::group]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.group (digests : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 103#u8, 114#u8, 111#u8, 117#u8, 112#u8
        ]))
  label.digest s digests

/-- [range_keys::label::RHO]
    Source: 'range-keys/src/label.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.label.RHO : Array Std.U8 14#usize :=
  Array.make 14#usize [
    114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
    115#u8, 47#u8, 114#u8, 104#u8, 111#u8
    ]

/-- [range_keys::label::LIST]
    Source: 'range-keys/src/label.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.label.LIST : Array Std.U8 15#usize :=
  Array.make 15#usize [
    114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
    115#u8, 47#u8, 108#u8, 105#u8, 115#u8, 116#u8
    ]

/-- [range_keys::label::request]:
    Source: 'range-keys/src/label.rs' -/
def _root_.range_keys.label.request
  (plan : Array Std.U8 64#usize) (mu : Array Std.U8 64#usize)
  (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
        115#u8, 47#u8, 114#u8, 101#u8, 113#u8, 117#u8, 101#u8, 115#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice plan)
  let s2 ← lift (Array.to_slice mu)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.chain s1 s2 message s3
  let s4 := alloc.vec.Vec.deref v
  label.digest s s4

/-- [range_keys::shape::STACK]
    Source: 'range-keys/src/shape.rs' -/
@[global_simps, irreducible] def _root_.range_keys.shape.STACK : Std.Usize := 131072#usize

/-- [range_keys::shape::{range_keys::shape::Group}::new]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.new
  (domain : Array Std.U8 32#usize) (list : Slice Std.U8) :
  Result (core.result.Result shape.Group Abort)
  := do
  let s ← lift (Array.to_slice label.LIST)
  let r ← nilas.list.List.decode_under s list
  match r with
  | core.result.Result.Ok list1 =>
    let i ← list1.n - 1#usize
    let f ← i / 3#usize
    if list1.n < 4#usize
    then ok (core.result.Result.Err Abort.List)
    else
      let i1 ← f + 1#usize
      if list1.t != i1
      then ok (core.result.Result.Err Abort.List)
      else
        let b ← nilas.list.List.distinct list1
        if b
        then
          let r1 ← nilas.params.row list1.t
          let s1 ← lift (Array.to_slice label.RHO)
          let s2 ← lift (Array.to_slice domain)
          let b1 ← nilas.list.Basis.under s1 s2
          ok (core.result.Result.Ok
            { list := list1, row := r1, basis := b1, n := list1.n, f })
        else ok (core.result.Result.Err Abort.List)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Malformed)

/-- [range_keys::shape::{range_keys::shape::Group}::list]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.impl.list (self : shape.Group) : Result nilas.list.List := do
  ok self.list

/-- [range_keys::shape::{range_keys::shape::Group}::row]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.impl.row (self : shape.Group) : Result nilas.params.Row := do
  ok self.row

/-- [range_keys::shape::{range_keys::shape::Group}::n]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.impl.n (self : shape.Group) : Result Std.Usize := do
  ok self.n

/-- [range_keys::shape::{range_keys::shape::Group}::f]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Group.impl.f (self : shape.Group) : Result Std.Usize := do
  ok self.f

/-- [range_keys::shape::{impl core::clone::Clone for range_keys::shape::Shape}::clone]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.Insts.CoreCloneClone.clone
  (self : shape.Shape) : Result shape.Shape := do
  ok self

/-- Trait implementation: [range_keys::shape::{impl core::clone::Clone for range_keys::shape::Shape}]
    Source: 'range-keys/src/shape.rs' -/
@[reducible]
def _root_.range_keys.shape.Shape.Insts.CoreCloneClone : core.clone.Clone shape.Shape := {
  clone := shape.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [range_keys::shape::{impl core::marker::Copy for range_keys::shape::Shape}]
    Source: 'range-keys/src/shape.rs' -/
@[reducible]
def _root_.range_keys.shape.Shape.Insts.CoreMarkerCopy : core.marker.Copy shape.Shape := {
  cloneInst := shape.Shape.Insts.CoreCloneClone
}

/-- [range_keys::shape::{impl core::fmt::Debug for range_keys::shape::Shape}::fmt]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.Insts.CoreFmtDebug.fmt
  (self : shape.Shape) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.nonces
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.spare_nonces
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) self.spare_keys
  core.fmt.Formatter.debug_struct_field3_finish f (Rust.toStr "Shape") (Rust.toStr
    "nonces") dyn (Rust.toStr "spare_nonces") dyn1 (Rust.toStr "spare_keys") dyn2

/-- Trait implementation: [range_keys::shape::{impl core::fmt::Debug for range_keys::shape::Shape}]
    Source: 'range-keys/src/shape.rs' -/
@[reducible]
def _root_.range_keys.shape.Shape.Insts.CoreFmtDebug : core.fmt.Debug shape.Shape := {
  fmt := shape.Shape.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [range_keys::shape::{impl core::marker::StructuralPartialEq for range_keys::shape::Shape}]
    Source: 'range-keys/src/shape.rs' -/
@[reducible]
def _root_.range_keys.shape.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq shape.Shape := {
}

/-- [range_keys::shape::{impl core::cmp::PartialEq<range_keys::shape::Shape> for range_keys::shape::Shape}::eq]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : shape.Shape) (other : shape.Shape) : Result Bool := do
  if self.nonces = other.nonces
  then
    if self.spare_nonces = other.spare_nonces
    then ok (self.spare_keys = other.spare_keys)
    else ok false
  else ok false

/-- Trait implementation: [range_keys::shape::{impl core::cmp::PartialEq<range_keys::shape::Shape> for range_keys::shape::Shape}]
    Source: 'range-keys/src/shape.rs' -/
@[reducible]
impl_def shape.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  shape.Shape shape.Shape := {
  eq := shape.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    shape.Shape.Insts.CoreCmpPartialEqShape
}

/-- [range_keys::shape::{impl core::cmp::Eq for range_keys::shape::Shape}::assert_fields_are_eq]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : shape.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [range_keys::shape::{impl core::cmp::Eq for range_keys::shape::Shape}]
    Source: 'range-keys/src/shape.rs' -/
@[reducible]
def _root_.range_keys.shape.Shape.Insts.CoreCmpEq : core.cmp.Eq shape.Shape := {
  partialEqInst := shape.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq := shape.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [range_keys::shape::{range_keys::shape::Shape}::new]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.new (nonces : Std.Usize) : Result shape.Shape := do
  ok { nonces, spare_nonces := 48#usize, spare_keys := 15#usize }

/-- [range_keys::shape::{range_keys::shape::Shape}::standard]:
    Source: 'range-keys/src/shape.rs' -/
def _root_.range_keys.shape.Shape.standard (group : shape.Group) : Result shape.Shape := do
  let i ← group.row.budget / 64#u32
  let room ← lift (UScalar.cast .Usize i)
  let room1 ← if room < 1024#usize
              then ok room
              else ok 1024#usize
  shape.Shape.new room1

/-- [range_keys::wire::index]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.index
  (bytes : Slice Std.U8) : Result (core.result.Result Std.Usize Abort) := do
  let i := Slice.len bytes
  if i < 4#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize bytes 0#usize
    let i2 ← Slice.index_usize bytes 1#usize
    let i3 ← Slice.index_usize bytes 2#usize
    let i4 ← Slice.index_usize bytes 3#usize
    let i5 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i2, i3, i4 ]))
    let i6 ← lift (UScalar.cast .Usize i5)
    ok (core.result.Result.Ok i6)

/-- [range_keys::wire::zero]: loop body 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop_body]
def _root_.range_keys.wire.zero_loop.body
  (a : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (any : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← Slice.index_usize a i
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, any1))

/-- [range_keys::wire::zero]: loop 0:
    Source: 'range-keys/src/wire.rs' -/
@[rust_loop]
def _root_.range_keys.wire.zero_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (any : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, any1) => wire.zero_loop.body a iter1 any1)
    (iter, any)

/-- [range_keys::wire::zero]:
    Source: 'range-keys/src/wire.rs' -/
def _root_.range_keys.wire.zero (a : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let any ← wire.zero_loop { start := 0#usize, «end» := i } a 0#u8
  ok (any = 0#u8)

end range_keys
