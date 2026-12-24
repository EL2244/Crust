-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedGroups.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::record::SID]
    Source: 'rime-earned/src/groups/record.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.record.SID : Result Std.Usize := do
  let i ← 6#usize + 64#usize
  i + 64#usize

/-- [rime_earned::groups::record::SALT]
    Source: 'rime-earned/src/groups/record.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.record.SALT : Result Std.Usize := do
  let i ← groups.record.SID
  i + 64#usize

/-- [rime_earned::groups::record::RHO]
    Source: 'rime-earned/src/groups/record.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.record.RHO : Result Std.Usize := do
  let i ← groups.record.SALT
  i + 64#usize

/-- [rime_earned::groups::record::IMAGE]
    Source: 'rime-earned/src/groups/record.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.record.IMAGE : Result Std.Usize := do
  let i ← groups.record.RHO
  i + 32#usize

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::values]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.values
  (self : groups.record.Record) (r : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let s := alloc.vec.Vec.deref self.bytes
  let i ← 736#usize * r
  let i1 ← groups.record.IMAGE
  let i2 ← i1 + i
  mldsa.encode.unpack s i2 23#u32

/-- [rime_earned::groups::record::sound_row]: loop body 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.record.sound_row_loop.body
  (x : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (seen : Array Bool 1024#usize) (count : Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    1024#usize) × Std.Usize × Bool) (Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (count, fits))
  | some c =>
    let i ← Array.index_usize x c
    let i1 ← i >>> 13#i32
    let high ← lift (UScalar.cast .Usize i1)
    let i2 ← lift (UScalar.hcast .I64 high)
    let i3 ← i2 <<< 13#i32
    let i4 ← i3 + 4096#i64
    let i5 ← Array.index_usize x c
    let i6 ← lift (i5 &&& 8191#u32)
    let i7 ← I64.Insts.CoreConvertFromU32.from i6
    let t ← i4 - i7
    let b : Bool ←
      if 0#i64 <= t
      then
        do
        let i8 ← I64.Insts.CoreConvertFromU32.from mldsa.ring.Q
        ok (t < i8)
      else ok false
    let b1 ← Array.index_usize seen high
    let i8 ← lift (core.convert.num.FromUsizeBool.from (¬ b1))
    let count1 ← count + i8
    let a ← Array.update seen high true
    ok (cont (iter1, a, count1, fits && b))

/-- [rime_earned::groups::record::sound_row]: loop 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.record.sound_row_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 256#usize)
  (seen : Array Bool 1024#usize) (count : Std.Usize) (fits : Bool) :
  Result (Std.Usize × Bool)
  := do
  loop
    (fun (iter1, seen1, count1, fits1) => groups.record.sound_row_loop.body x
      iter1 seen1 count1 fits1)
    (iter, seen, count, fits)

/-- [rime_earned::groups::record::sound_row]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.sound_row (x : Array Std.U32 256#usize) : Result Bool := do
  let seen := Array.repeat 1024#usize false
  let (count, fits) ←
    groups.record.sound_row_loop { start := 0#usize, «end» := 256#usize } x
      seen 0#usize true
  if fits
  then ok (count >= 128#usize)
  else ok false

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::sound]: loop body 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.record.Record.sound_loop.body
  (r : params.Row) (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (v : alloc.vec.Vec Std.U8) (b : Bool) (iter : core.ops.range.Range Std.Usize)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some r1 =>
    let a2 ←
      groups.record.Record.values
        {
          «class» := { row := r, alpha := a, weights := a1 },
          bytes := v,
          run := b
        } r1
    let b1 ← groups.record.sound_row a2
    ok (cont (iter1, fits && b1))

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::sound]: loop 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.record.Record.sound_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (v : alloc.vec.Vec Std.U8) (b : Bool) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => groups.record.Record.sound_loop.body r a a1 v b
      iter1 fits1)
    (iter, fits)

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::sound]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.sound
  (self : groups.record.Record) : Result Bool := do
  let i ← params.Row.k2 self.class.row
  groups.record.Record.sound_loop { start := 0#usize, «end» := i }
    self.class.row self.class.alpha self.class.weights self.bytes self.run true

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::len]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.len
  («class» : groups.class.Class) : Result Std.Usize := do
  let i ← params.Row.k2 «class».row
  let i1 ← 736#usize * i
  let i2 ← groups.record.IMAGE
  i2 + i1

/-- [rime_earned::groups::record::head]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.head
  (d : groups.describe.Description) : Result (alloc.vec.Vec Std.U8) := do
  let y ←
    lift (Std.Array.to_slice
      (Array.make 6#usize [ 1#u8, d.class.row.number, 0#u8, 0#u8, 0#u8, 0#u8 ]
      : Array Std.U8 6#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← groups.class.Class.digest d.class
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let s1 ← lift (Array.to_slice d.did)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::read]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.read
  (d : groups.describe.Description) (bytes : Slice Std.U8) :
  Result (core.result.Result groups.record.Record Abort)
  := do
  let i := Slice.len bytes
  let i1 ← groups.record.Record.len d.class
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← groups.record.SID
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := i2 }
    let v ← groups.record.head d
    let s1 := alloc.vec.Vec.deref v
    let b ← capped.wipe.same s s1
    if b
    then
      let c ← groups.class.Class.Insts.CoreCloneClone.clone d.class
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
      let b1 ←
        groups.record.Record.sound
          { «class» := c, bytes := v1, run := (¬ d.dealt) }
      if b1
      then
        ok (core.result.Result.Ok
          { «class» := c, bytes := v1, run := (¬ d.dealt) })
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::groups::record::lifted]: loop body 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.record.lifted_loop.body
  (high : Array Std.U32 256#usize) (low : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize high c
    let i1 ← i <<< 13#i32
    let i2 ← Array.index_usize low c
    let i3 ← 4096#i32 - i2
    let i4 ← lift (IScalar.hcast .U32 i3)
    let i5 ← i1 + i4
    let a ← Array.update out c i5
    ok (cont (iter1, a))

/-- [rime_earned::groups::record::lifted]: loop 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.record.lifted_loop
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.U32 256#usize)
  (low : Array Std.I32 256#usize) (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => groups.record.lifted_loop.body high low iter1 out1)
    (iter, out)

/-- [rime_earned::groups::record::lifted]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.lifted
  (t : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  let p ← mldsa.round.power2rounds t
  let out := Array.repeat 256#usize 0#u32
  let (high, low) := p
  groups.record.lifted_loop { start := 0#usize, «end» := 256#usize } high low
    out

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::new]: loop body 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.record.Record.new_loop.body
  (t : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some r =>
    let a ← Slice.index_usize t r
    let a1 ← groups.record.lifted a
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
    let i ← 736#usize * r
    let i1 ← groups.record.IMAGE
    let i2 ← i1 + i
    let s1 ← mldsa.encode.pack a1 23#u32 s i2
    let bytes1 := deref_mut_back s1
    ok (cont (iter1, bytes1))

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::new]: loop 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.record.Record.new_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => groups.record.Record.new_loop.body t iter1 bytes1)
    (iter, bytes)

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::new]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.new
  (d : groups.describe.Description) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (rho : Array Std.U8 32#usize)
  (t : Slice (Array Std.U32 256#usize)) :
  Result (core.result.Result groups.record.Record Abort)
  := do
  let bytes ← groups.record.head d
  let s ← lift (Array.to_slice sid)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
  let s1 ← lift (Array.to_slice salt)
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s1
  let s2 ← lift (Array.to_slice rho)
  let bytes3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes2 s2
  let i ← groups.record.Record.len d.class
  let bytes4 ← alloc.vec.Vec.resize core.clone.CloneU8 bytes3 i 0#u8
  let i1 := Slice.len t
  let bytes5 ←
    groups.record.Record.new_loop { start := 0#usize, «end» := i1 } t bytes4
  let s3 := alloc.vec.Vec.deref bytes5
  groups.record.Record.read d s3

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::name]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.name
  (self : groups.record.Record) : Result (Array Std.U8 64#usize) := do
  if self.run
  then
    let s ←
      lift (Array.to_slice
        (Array.make 6#usize [ 114#u8, 117#u8, 110#u8, 45#u8, 105#u8, 100#u8 ]))
    let i ← groups.draw.hx s
    let s1 := alloc.vec.Vec.deref self.bytes
    let i1 ← groups.draw.Input.part i s1
    groups.draw.Input.public i1
  else
    let s ← lift (Array.to_slice (Array.make 2#usize [ 105#u8, 100#u8 ]))
    let i ← groups.draw.hx s
    let s1 := alloc.vec.Vec.deref self.bytes
    let i1 ← groups.draw.Input.part i s1
    groups.draw.Input.public i1

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::source]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.source
  (self : groups.record.Record) : Result groups.copies.Source := do
  let s := alloc.vec.Vec.deref self.bytes
  let i ← groups.record.SID
  let a ← pack.digest_at s i
  let s1 := alloc.vec.Vec.deref self.bytes
  let i1 ← groups.record.SALT
  let a1 ← pack.digest_at s1 i1
  groups.copies.Source.new self.class a a1

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::split]: loop body 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.record.Record.split_loop.body
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.U32 256#usize)
  (low : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × (Array Std.I32 256#usize)) ((Array Std.U32 256#usize) × (Array
    Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some c =>
    let i ← Array.index_usize high c
    let i1 ← lift (i &&& 8191#u32)
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← 4096#i32 - i2
    let a ← Array.update low c i3
    let i4 ← Array.index_usize high c
    let i5 ← i4 >>> 13#i32
    let a1 ← Array.update high c i5
    ok (cont (iter1, a1, a))

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::split]: loop 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.record.Record.split_loop
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.U32 256#usize)
  (low : Array Std.I32 256#usize) :
  Result ((Array Std.U32 256#usize) × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, high1, low1) => groups.record.Record.split_loop.body iter1
      high1 low1)
    (iter, high, low)

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::split]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.split
  (self : groups.record.Record) (r : Std.Usize) :
  Result ((Array Std.U32 256#usize) × (Array Std.I32 256#usize))
  := do
  let high ← groups.record.Record.values self r
  let low := Array.repeat 256#usize 0#i32
  groups.record.Record.split_loop { start := 0#usize, «end» := 256#usize } high
    low

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::group]: loop body 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.record.Record.group_loop.body
  (row : params.Row) (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (v : alloc.vec.Vec Std.U8) (b : Bool) (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I32 256#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some r =>
    let (a2, a3) ←
      groups.record.Record.split
        { «class» := { row, alpha := a, weights := a1 }, bytes := v, run := b }
        r
    let high1 ← alloc.vec.Vec.push high a2
    let low1 ← alloc.vec.Vec.push low a3
    ok (cont (iter1, high1, low1))

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::group]: loop 0:
    Source: 'rime-earned/src/groups/record.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.record.Record.group_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (v : alloc.vec.Vec Std.U8) (b : Bool)
  (high : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, high1, low1) => groups.record.Record.group_loop.body row a a1
      v b iter1 high1 low1)
    (iter, high, low)

/-- [rime_earned::groups::record::{rime_earned::groups::record::Record}::group]:
    Source: 'rime-earned/src/groups/record.rs' -/
def _root_.rime_earned.groups.record.Record.group
  (self : groups.record.Record) (gid : Array Std.U8 64#usize) :
  Result (core.result.Result group.Group Abort)
  := do
  let rho := Array.repeat 32#usize 0#u8
  let i ← params.Row.k2 self.class.row
  let (high, low) ←
    groups.record.Record.group_loop { start := 0#usize, «end» := i }
      self.class.row self.class.alpha self.class.weights self.bytes self.run
      (alloc.vec.Vec.new (Array Std.U32 256#usize)) (alloc.vec.Vec.new (Array
      Std.I32 256#usize))
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let i1 ← groups.record.RHO
  let i2 ← groups.record.IMAGE
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.bytes { start := i1, «end» := i2 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i3 ← mldsa.params.Set.pk_len self.class.row.set
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let rho1 := to_slice_mut_back s2
  let s3 := alloc.vec.Vec.deref high
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let s5 ← mldsa.encode.pk_encode self.class.row.set rho1 s3 s4
  let s6 := alloc.vec.Vec.deref self.bytes
  let i4 ← groups.record.SID
  let i5 ← i4 - 64#usize
  let a ← pack.digest_at s6 i5
  let pk1 := deref_mut_back s5
  let s7 := alloc.vec.Vec.deref pk1
  group.Group.new self.class.row a gid s7 low (alloc.vec.Vec.new (alloc.vec.Vec
    (Array Std.U32 256#usize)))

end rime_earned
