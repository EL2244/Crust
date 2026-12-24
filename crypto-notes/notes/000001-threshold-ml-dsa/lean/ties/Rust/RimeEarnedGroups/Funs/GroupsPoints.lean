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

/-- [rime_earned::groups::points::SHORT]
    Source: 'rime-earned/src/groups/points.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.points.SHORT : Std.Usize := 640#usize

/-- [rime_earned::groups::points::below]: loop body 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.below_loop.body
  (mask : Std.U32) (bound : Std.U32) (polys : Std.Usize)
  (stream : mldsa.keccak.Stream)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (c : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))) × Std.Usize) (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let i ← 256#usize * polys
  if c < i
  then
    let (i1, stream1) ← mldsa.keccak.Stream.byte stream
    let i2 ← lift (core.convert.num.FromU32U8.from i1)
    let (i3, stream2) ← mldsa.keccak.Stream.byte stream1
    let i4 ← lift (core.convert.num.FromU32U8.from i3)
    let i5 ← i4 <<< 8#i32
    let low ← lift (i2 ||| i5)
    let (i6, stream3) ← mldsa.keccak.Stream.byte stream2
    let i7 ← lift (core.convert.num.FromU32U8.from i6)
    let i8 ← i7 <<< 16#i32
    let i9 ← lift (low ||| i8)
    let value ← lift (i9 &&& mask)
    let i10 ← lift (core.num.U32.wrapping_sub value bound)
    let i11 ← i10 >>> 31#i32
    let i12 ← ct.open core.marker.CopyU32 i11
    if i12 = 1#u32
    then
      let i13 ← c / 256#usize
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) out i13
      let i14 ← c % 256#usize
      let a1 ← Array.update a i14 value
      let c1 ← c + 1#usize
      let v := index_mut_back a1
      ok (cont (stream3, v, c1))
    else ok (cont (stream3, out, c))
  else ok (done out)

/-- [rime_earned::groups::points::below]: loop 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.below_loop
  (mask : Std.U32) (bound : Std.U32) (polys : Std.Usize)
  (stream : mldsa.keccak.Stream)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (c : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (stream1, out1, c1) => groups.points.below_loop.body mask bound polys
      stream1 out1 c1)
    (stream, out, c)

/-- [rime_earned::groups::points::below]:
    Source: 'rime-earned/src/groups/points.rs' -/
def _root_.rime_earned.groups.points.below
  (x : mldsa.keccak.Xof) (mask : Std.U32) (bound : Std.U32) (polys : Std.Usize)
  :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let stream ← mldsa.keccak.Xof.finish x
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      polys
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  groups.points.below_loop mask bound polys stream out 0#usize

/-- [rime_earned::groups::points::add_times]: loop body 1:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.add_times_loop0_loop0.body
  («by» : Std.U32) («from» : Slice (Array Std.U32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i ← lift (core.convert.num.FromU64U32.from «by»)
    let a ← Slice.index_usize «from» j
    let i1 ← Array.index_usize a c
    let i2 ← lift (core.convert.num.FromU64U32.from i1)
    let term ← lift (core.num.U64.wrapping_mul i i2)
    let a1 ← Slice.index_usize «to» j
    let i3 ← Array.index_usize a1 c
    let i4 ← lift (core.convert.num.FromU64U32.from i3)
    let i5 ← lift (core.num.U64.wrapping_add term i4)
    let i6 ← prime.reduce i5
    let (a2, index_mut_back) ← Slice.index_mut_usize «to» j
    let a3 ← Array.update a2 c i6
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::groups::points::add_times]: loop 1:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.add_times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) («by» : Std.U32)
  («from» : Slice (Array Std.U32 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, to1) => groups.points.add_times_loop0_loop0.body «by» «from» j
      iter1 to1)
    (iter, «to»)

/-- [rime_earned::groups::points::add_times]: loop body 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.add_times_loop0.body
  («by» : Std.U32) («from» : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let to1 ←
      groups.points.add_times_loop0_loop0
        { start := 0#usize, «end» := 256#usize } «to» «by» «from» j
    ok (cont (iter1, to1))

/-- [rime_earned::groups::points::add_times]: loop 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.add_times_loop0
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) («by» : Std.U32)
  («from» : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, to1) => groups.points.add_times_loop0.body «by» «from» iter1
      to1)
    (iter, «to»)

/-- [rime_earned::groups::points::add_times]:
    Source: 'rime-earned/src/groups/points.rs' -/
def _root_.rime_earned.groups.points.add_times
  («to» : Slice (Array Std.U32 256#usize)) («by» : Std.U32)
  («from» : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len «to»
  groups.points.add_times_loop0 { start := 0#usize, «end» := i } «to» «by»
    «from»

/-- [rime_earned::groups::points::weight]: loop body 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.weight_loop.body
  (points : Slice Std.U32) (a : Std.Usize) (x : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U32) (under : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, under))
  | some b =>
    if b != a
    then
      let i ← prime.PRIME
      let i1 ← x + i
      let i2 ← Slice.index_usize points b
      let i3 ← i1 - i2
      let i4 ← prime.PRIME
      let i5 ← i3 % i4
      let above1 ← prime.mul above i5
      let i6 ← Slice.index_usize points a
      let i7 ← prime.PRIME
      let i8 ← i6 + i7
      let i9 ← Slice.index_usize points b
      let i10 ← i8 - i9
      let i11 ← prime.PRIME
      let i12 ← i10 % i11
      let under1 ← prime.mul under i12
      ok (cont (iter1, above1, under1))
    else ok (cont (iter1, above, under))

/-- [rime_earned::groups::points::weight]: loop 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.weight_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (a : Std.Usize) (x : Std.U32) (above : Std.U32) (under : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, under1) => groups.points.weight_loop.body points a x
      iter1 above1 under1)
    (iter, above, under)

/-- [rime_earned::groups::points::weight]:
    Source: 'rime-earned/src/groups/points.rs' -/
def _root_.rime_earned.groups.points.weight
  (points : Slice Std.U32) (a : Std.Usize) (x : Std.U32) : Result Std.U32 := do
  let i := Slice.len points
  let (above, under) ←
    groups.points.weight_loop { start := 0#usize, «end» := i } points a x 1#u32
      1#u32
  let i1 ← prime.inverse under
  prime.mul above i1

/-- [rime_earned::groups::points::through]: loop body 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.through_loop.body
  (points : Slice Std.U32)
  (values : Slice (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← groups.points.weight points a x
    let w ← Slice.index_usize values a
    let s1 := alloc.vec.Vec.deref w
    let s2 ← groups.points.add_times s i s1
    let v := deref_mut_back s2
    ok (cont (iter1, v))

/-- [rime_earned::groups::points::through]: loop 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.through_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (values : Slice (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (x : Std.U32)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => groups.points.through_loop.body points values x iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::points::through]:
    Source: 'rime-earned/src/groups/points.rs' -/
def _root_.rime_earned.groups.points.through
  (points : Slice Std.U32)
  (values : Slice (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (x : Std.U32) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let w ← Slice.index_usize values 0#usize
  let i := alloc.vec.Vec.len w
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len points
  groups.points.through_loop { start := 0#usize, «end» := i1 } points values x
    out

/-- [rime_earned::groups::points::packed]: loop body 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.packed_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize x j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← groups.points.SHORT * j
    let s1 ← mldsa.encode.pack a 20#u32 s i
    let v := deref_mut_back s1
    ok (cont (iter1, v))

/-- [rime_earned::groups::points::packed]: loop 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.packed_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => groups.points.packed_loop.body x iter1 out1)
    (iter, out)

/-- [rime_earned::groups::points::packed]:
    Source: 'rime-earned/src/groups/points.rs' -/
def _root_.rime_earned.groups.points.packed
  (x : Slice (Array Std.U32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len x
  let i1 ← groups.points.SHORT * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len x
  groups.points.packed_loop { start := 0#usize, «end» := i2 } x out

/-- [rime_earned::groups::points::reduced]: loop body 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.reduced_loop.body
  (x : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let i ← Array.index_usize x c
    let i1 ← prime.PRIME
    ok (cont (iter1, all && (i < i1)))

/-- [rime_earned::groups::points::reduced]: loop 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 256#usize)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => groups.points.reduced_loop.body x iter1 all1)
    (iter, all)

/-- [rime_earned::groups::points::reduced]:
    Source: 'rime-earned/src/groups/points.rs' -/
@[reducible]
def _root_.rime_earned.groups.points.reduced (x : Array Std.U32 256#usize) : Result Bool := do
  groups.points.reduced_loop { start := 0#usize, «end» := 256#usize } x true

/-- [rime_earned::groups::points::unpacked]: loop body 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.points.unpacked_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × Bool) ((alloc.vec.Vec (Array Std.U32 256#usize)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, all))
  | some j =>
    let i ← groups.points.SHORT * j
    let a ← mldsa.encode.unpack b i 20#u32
    let out1 ← alloc.vec.Vec.push out a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) out1 j
    let b1 ← groups.points.reduced a1
    ok (cont (iter1, out1, all && b1))

/-- [rime_earned::groups::points::unpacked]: loop 0:
    Source: 'rime-earned/src/groups/points.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.points.unpacked_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (all : Bool) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, all1) => groups.points.unpacked_loop.body b iter1 out1
      all1)
    (iter, out, all)

/-- [rime_earned::groups::points::unpacked]:
    Source: 'rime-earned/src/groups/points.rs' -/
def _root_.rime_earned.groups.points.unpacked
  (b : Slice Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Bool)
  := do
  let i := Slice.len b
  let i1 ← i / groups.points.SHORT
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i1
  let i2 := Slice.len b
  let i3 ← i2 / groups.points.SHORT
  groups.points.unpacked_loop { start := 0#usize, «end» := i3 } b out true

end rime_earned
