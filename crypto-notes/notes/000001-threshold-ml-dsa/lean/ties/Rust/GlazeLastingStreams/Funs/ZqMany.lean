-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingStreams.Types
import Rust.GlazeLastingStreams.Funs.Lanes
import Rust.GlazeLastingStreams.Funs.ZeroizeSrcLib
import Rust.Std.Extra.StrLen
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::zq::many::fill]: loop body 1:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.many.fill_loop0_loop0.body
  (starts : Slice zq.many.Start) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sponges : lanes.Sponges 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges
    4#usize)) (lanes.Sponges 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sponges)
  | some w =>
    let s ← Slice.index_usize starts l
    let i ← Array.index_usize s w
    let (a, index_mut_back) ← Array.index_mut_usize sponges.state w
    let a1 ← Array.update a l i
    let a2 := index_mut_back a1
    ok (cont (iter1, { sponges with state := a2 }))

/-- [glaze_lasting::zq::many::fill]: loop 1:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.many.fill_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (starts : Slice zq.many.Start)
  (sponges : lanes.Sponges 4#usize) (l : Std.Usize) :
  Result (lanes.Sponges 4#usize)
  := do
  loop
    (fun (iter1, sponges1) => zq.many.fill_loop0_loop0.body starts l iter1
      sponges1)
    (iter, sponges)

/-- [glaze_lasting::zq::many::fill]: loop body 0:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.many.fill_loop0.body
  (starts : Slice zq.many.Start) (iter : core.ops.range.Range Std.Usize)
  (sponges : lanes.Sponges 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges
    4#usize)) (lanes.Sponges 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sponges)
  | some l =>
    let sponges1 ←
      zq.many.fill_loop0_loop0 { start := 0#usize, «end» := 25#usize } starts
        sponges l
    ok (cont (iter1, sponges1))

/-- [glaze_lasting::zq::many::fill]: loop 0:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.many.fill_loop0
  (iter : core.ops.range.Range Std.Usize) (starts : Slice zq.many.Start)
  (sponges : lanes.Sponges 4#usize) :
  Result (lanes.Sponges 4#usize)
  := do
  loop
    (fun (iter1, sponges1) => zq.many.fill_loop0.body starts iter1 sponges1)
    (iter, sponges)

/-- [glaze_lasting::zq::many::fill]: loop body 4:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.many.fill_loop1_loop0_loop0.body
  (sponges : lanes.Sponges 4#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    136#usize)) ((lanes.Sponges 4#usize) × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sponges, bytes))
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := i, «end» := i2 }
    let a ← Array.index_usize sponges.state w
    let i3 ← Array.index_usize a l
    let a1 ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let bytes1 := index_mut_back s2
    ok (cont (iter1, bytes1))

/-- [glaze_lasting::zq::many::fill]: loop 4:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.many.fill_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sponges : lanes.Sponges 4#usize)
  (bytes : Array Std.U8 136#usize) (l : Std.Usize) :
  Result ((lanes.Sponges 4#usize) × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, bytes1) => zq.many.fill_loop1_loop0_loop0.body sponges l iter1
      bytes1)
    (iter, bytes)

/-- [glaze_lasting::zq::many::fill]: loop body 3:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.many.fill_loop1_loop0.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice zq.Zq) (sponges : lanes.Sponges 4#usize)
  (done1 : Array Std.Usize 4#usize) (bytes : Array Std.U8 136#usize)
  (eight : Array zq.Zq 8#usize) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq) ×
    (lanes.Sponges 4#usize) × (Array Std.Usize 4#usize) × (Array Std.U8
    136#usize) × (Array zq.Zq 8#usize) × Std.Usize) ((Slice zq.Zq) ×
    (lanes.Sponges 4#usize) × (Array Std.Usize 4#usize) × (Array Std.U8
    136#usize) × (Array zq.Zq 8#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sponges, done1, bytes, eight, left))
  | some l =>
    let (sponges1, bytes1) ←
      zq.many.fill_loop1_loop0_loop0 { start := 0#usize, «end» := 17#usize }
        sponges bytes l
    let s ← lift (Array.to_slice bytes1)
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut eight)
    let (kept, s2) ← zq.keep s s1 0#usize
    let i ← Array.index_usize done1 l
    let due ← count - i
    let i1 ← l * count
    let i2 ← Array.index_usize done1 l
    let «at» ← i1 + i2
    let (eight1, taken) ←
      if kept < due
      then let eight2 := to_slice_mut_back s2
           ok (eight2, kept)
      else let eight2 := to_slice_mut_back s2
           ok (eight2, due)
    let i3 ← «at» + taken
    let (s3, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) out
        { start := «at», «end» := i3 }
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) eight1
        { «end» := taken }
    let s5 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s3 s4
    let i4 ← Array.index_usize done1 l
    let i5 ← i4 + taken
    let a ← Array.update done1 l i5
    let left1 ← left - taken
    let out1 := index_mut_back s5
    ok (cont (iter1, out1, sponges1, a, bytes1, eight1, left1))

/-- [glaze_lasting::zq::many::fill]: loop 3:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.many.fill_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (out : Slice zq.Zq) (sponges : lanes.Sponges 4#usize)
  (done1 : Array Std.Usize 4#usize) (bytes : Array Std.U8 136#usize)
  (eight : Array zq.Zq 8#usize) (left : Std.Usize) :
  Result ((Slice zq.Zq) × (lanes.Sponges 4#usize) × (Array Std.Usize 4#usize) ×
    (Array Std.U8 136#usize) × (Array zq.Zq 8#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, sponges1, done2, bytes1, eight1, left1) =>
      zq.many.fill_loop1_loop0.body count iter1 out1 sponges1 done2 bytes1
      eight1 left1)
    (iter, out, sponges, done1, bytes, eight, left)

/-- [glaze_lasting::zq::many::fill]: loop body 2:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.many.fill_loop1.body
  (starts : Slice zq.many.Start) (count : Std.Usize) (out : Slice zq.Zq)
  (sponges : lanes.Sponges 4#usize) (done1 : Array Std.Usize 4#usize)
  (bytes : Array Std.U8 136#usize) (eight : Array zq.Zq 8#usize)
  (left : Std.Usize) :
  Result (ControlFlow ((Slice zq.Zq) × (lanes.Sponges 4#usize) × (Array
    Std.Usize 4#usize) × (Array Std.U8 136#usize) × (Array zq.Zq 8#usize) ×
    Std.Usize) ((Slice zq.Zq) × (Array Std.U8 136#usize) × (Array zq.Zq
    8#usize)))
  := do
  if left > 0#usize
  then
    let sponges1 ← lanes.Sponges.whole sponges
    let i := Slice.len starts
    let (out1, sponges2, done2, bytes1, eight1, left1) ←
      zq.many.fill_loop1_loop0 { start := 0#usize, «end» := i } count out
        sponges1 done1 bytes eight left
    ok (cont (out1, sponges2, done2, bytes1, eight1, left1))
  else ok (done (out, bytes, eight))

/-- [glaze_lasting::zq::many::fill]: loop 2:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.many.fill_loop1
  (starts : Slice zq.many.Start) (count : Std.Usize) (out : Slice zq.Zq)
  (sponges : lanes.Sponges 4#usize) (done1 : Array Std.Usize 4#usize)
  (bytes : Array Std.U8 136#usize) (eight : Array zq.Zq 8#usize)
  (left : Std.Usize) :
  Result ((Slice zq.Zq) × (Array Std.U8 136#usize) × (Array zq.Zq 8#usize))
  := do
  loop
    (fun (out1, sponges1, done2, bytes1, eight1, left1) =>
      zq.many.fill_loop1.body starts count out1 sponges1 done2 bytes1 eight1
      left1)
    (out, sponges, done1, bytes, eight, left)

/-- [glaze_lasting::zq::many::fill]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.fill
  (starts : Slice zq.many.Start) (count : Std.Usize) (out : Slice zq.Zq) :
  Result (Slice zq.Zq)
  := do
  let sponges ← lanes.Sponges.empty 4#usize
  let done1 := Array.repeat 4#usize 0#usize
  let bytes := Array.repeat 136#usize 0#u8
  let eight := Array.repeat 8#usize zq.Zq.ZERO
  let i := Slice.len starts
  let left ← i * count
  let i1 := Slice.len starts
  let sponges1 ←
    zq.many.fill_loop0 { start := 0#usize, «end» := i1 } starts sponges
  let (out1, bytes1, eight1) ←
    zq.many.fill_loop1 starts count out sponges1 done1 bytes eight left
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) eight1
  ok out1

/-- [glaze_lasting::zq::many::{impl core::ops::drop::Drop for glaze_lasting::zq::many::Start}::drop]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.Start.Insts.CoreOpsDropDrop.drop
  (self : zq.many.Start) : Result zq.many.Start := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- [glaze_lasting::zq::many::{glaze_lasting::zq::many::Start}::after]: loop body 0:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.many.Start.after_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some block =>
    let a1 ← if block > 0#usize
             then mldsa.keccak.keccak_p a 24#usize
             else ok a
    let a2 ← lanes.soak a1 bytes block
    ok (cont (iter1, a2))

/-- [glaze_lasting::zq::many::{glaze_lasting::zq::many::Start}::after]: loop 0:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.many.Start.after_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (a : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, a1) => zq.many.Start.after_loop.body bytes iter1 a1)
    (iter, a)

/-- [glaze_lasting::zq::many::{glaze_lasting::zq::many::Start}::after]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.Start.after (bytes : Slice Std.U8) : Result zq.many.Start := do
  let a := Array.repeat 25#usize 0#u64
  let i := Slice.len bytes
  let i1 ← i / 136#usize
  let a1 ← zq.many.Start.after_loop { start := 0#usize, «end» := i1 } bytes a
  ok a1

/-- [glaze_lasting::zq::many::ended]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.ended
  (out : alloc.vec.Vec Std.U8) (keyed : Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ←
    if keyed
    then
      do
      let s ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, 1#u8 ]))
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    else ok out
  alloc.vec.Vec.push out1 4#u8

/-- [glaze_lasting::zq::many::string]: loop body 0:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.many.string_loop.body
  (s : Slice Std.U8) (size : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if size < 4#usize
  then
    let i := Slice.len s
    let i1 ← 8#usize * i
    let i2 ← 8#usize * size
    let i3 ← i1 >>> i2
    if i3 != 0#usize
    then let size1 ← size + 1#usize
         ok (cont size1)
    else ok (done size)
  else ok (done size)

/-- [glaze_lasting::zq::many::string]: loop 0:
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.many.string_loop
  (s : Slice Std.U8) (size : Std.Usize) : Result Std.Usize := do
  loop
    (fun size1 => zq.many.string_loop.body s size1)
    size

/-- [glaze_lasting::zq::many::string]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.string
  (out : alloc.vec.Vec Std.U8) (s : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len s
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← 8#u32 * i1
  let bits ← lift (core.num.U32.to_be_bytes i2)
  let size ← zq.many.string_loop s 1#usize
  let i3 ← lift (UScalar.cast .U8 size)
  let out1 ← alloc.vec.Vec.push out i3
  let i4 ← 4#usize - size
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bits
      { start := i4 }
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s

/-- [glaze_lasting::zq::many::padded]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.padded
  (out : alloc.vec.Vec Std.U8) (first : Slice Std.U8)
  (second : Option (Slice Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 1#u8, 136#u8 ]))
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let out2 ← zq.many.string out1 first
  let out3 ←
    match second with
    | none => ok out2
    | some second1 => zq.many.string out2 second1
  let i := alloc.vec.Vec.len out3
  let i1 ← core.num.Usize.div_ceil i 136#usize
  let i2 ← i1 * 136#usize
  alloc.vec.Vec.resize core.clone.CloneU8 out3 i2 0#u8

/-- [glaze_lasting::zq::many::keyed]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.keyed
  (out : alloc.vec.Vec Std.U8) (key : Option (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match key with
  | none => ok out
  | some key1 => let s ← lift (Array.to_slice key1)
                 zq.many.padded out s none

/-- [glaze_lasting::zq::many::room]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.room
  (parts : Slice (Slice Std.U8)) («from» : Std.Usize) : Result Std.Usize := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let i1 := Slice.len s
    let i2 ← i1 + 5#usize
    let i3 ← «from» + 1#usize
    let i4 ← zq.many.room parts i3
    i2 + i4
  else ok 0#usize
partial_fixpoint

/-- [glaze_lasting::zq::many::strings]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.strings
  (out : alloc.vec.Vec Std.U8) (parts : Slice (Slice Std.U8))
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let out1 ← zq.many.string out s
    let i1 ← «from» + 1#usize
    zq.many.strings out1 parts i1
  else ok out
partial_fixpoint

/-- [glaze_lasting::zq::many::{glaze_lasting::zq::many::Start}::new]:
    Source: 'glaze/lasting/src/zq/many.rs' -/
def _root_.glaze_lasting.zq.many.Start.new
  (key : Option (Array Std.U8 32#usize)) (label : Str) (first : Slice Std.U8)
  (parts : Slice (Slice Std.U8)) :
  Result zq.many.Start
  := do
  let i ← 4#usize * 136#usize
  let i1 ← core.str.Str.len label
  let i2 ← i + i1
  let i3 := Slice.len first
  let i4 ← i2 + i3
  let i5 ← zq.many.room parts 0#usize
  let room ← i4 + i5
  let v := alloc.vec.Vec.with_capacity Std.U8 room
  let bytes ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let b := core.option.Option.is_some key
  if b
  then
    let s ←
      lift (Array.to_slice (Array.make 4#usize [ 75#u8, 77#u8, 65#u8, 67#u8 ]))
    let s1 ← core.str.Str.as_bytes label
    let v2 ← zq.many.padded v1 s (some s1)
    let bytes1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
    let v4 ← zq.many.keyed v3 key
    let bytes2 := deref_mut_back1 v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes2
    let v6 ← zq.many.string v5 first
    let bytes3 := deref_mut_back2 v6
    let (v7, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes3
    let v8 ← zq.many.strings v7 parts 0#usize
    let bytes4 := deref_mut_back3 v8
    let (v9, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes4
    let b1 := core.option.Option.is_some key
    let v10 ← zq.many.ended v9 b1
    let bytes5 := deref_mut_back4 v10
    let v11 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes5
    let i6 := alloc.vec.Vec.len v11
    let blocks ← core.num.Usize.div_ceil i6 136#usize
    let (v12, deref_mut_back5) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes5
    let i7 ← 136#usize * blocks
    let v13 ← alloc.vec.Vec.resize core.clone.CloneU8 v12 i7 0#u8
    let bytes6 := deref_mut_back5 v13
    let (v14, deref_mut_back6) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes6
    let i8 ← 136#usize * blocks
    let i9 ← i8 - 1#usize
    let (i10, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        v14 i9
    let i11 ← lift (i10 ^^^ 128#u8)
    let v15 := index_mut_back i11
    let bytes7 := deref_mut_back6 v15
    let v16 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes7
    let s2 := alloc.vec.Vec.deref v16
    zq.many.Start.after s2
  else
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let s1 ← core.str.Str.as_bytes label
    let v2 ← zq.many.padded v1 s (some s1)
    let bytes1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
    let v4 ← zq.many.keyed v3 key
    let bytes2 := deref_mut_back1 v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes2
    let v6 ← zq.many.string v5 first
    let bytes3 := deref_mut_back2 v6
    let (v7, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes3
    let v8 ← zq.many.strings v7 parts 0#usize
    let bytes4 := deref_mut_back3 v8
    let (v9, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes4
    let b1 := core.option.Option.is_some key
    let v10 ← zq.many.ended v9 b1
    let bytes5 := deref_mut_back4 v10
    let v11 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes5
    let i6 := alloc.vec.Vec.len v11
    let blocks ← core.num.Usize.div_ceil i6 136#usize
    let (v12, deref_mut_back5) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes5
    let i7 ← 136#usize * blocks
    let v13 ← alloc.vec.Vec.resize core.clone.CloneU8 v12 i7 0#u8
    let bytes6 := deref_mut_back5 v13
    let (v14, deref_mut_back6) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes6
    let i8 ← 136#usize * blocks
    let i9 ← i8 - 1#usize
    let (i10, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        v14 i9
    let i11 ← lift (i10 ^^^ 128#u8)
    let v15 := index_mut_back i11
    let bytes7 := deref_mut_back6 v15
    let v16 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes7
    let s2 := alloc.vec.Vec.deref v16
    zq.many.Start.after s2

/-- Trait implementation: [glaze_lasting::zq::many::{impl core::ops::drop::Drop for glaze_lasting::zq::many::Start}]
    Source: 'glaze/lasting/src/zq/many.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.many.Start.Insts.CoreOpsDropDrop : core.ops.drop.Drop zq.many.Start := {
  drop := zq.many.Start.Insts.CoreOpsDropDrop.drop
}

end glaze_lasting
