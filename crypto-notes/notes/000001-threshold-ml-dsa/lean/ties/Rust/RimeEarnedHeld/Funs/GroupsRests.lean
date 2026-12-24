-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.GroupsClass
import Rust.RimeEarnedHeld.Funs.GroupsCopies
import Rust.RimeEarnedHeld.Funs.GroupsDraw
import Rust.RimeEarnedHeld.Funs.GroupsSets
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::rests::WHOLE]
    Source: 'rime-earned/src/groups/rests.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.rests.WHOLE : Result Std.U32 :=
  groups.class.BITS + groups.class.GRID

/-- [rime_earned::groups::rests::FINE]
    Source: 'rime-earned/src/groups/rests.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.rests.FINE : Result Std.U32 := do
  let i ← groups.rests.WHOLE
  i - 10#u32

/-- [rime_earned::groups::rests::add]: loop body 1:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.add_loop0_loop0.body
  (weight : Std.I64) (x : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let a ← Slice.index_usize sum l
    let i ← Array.index_usize a c
    let a1 ← Slice.index_usize x l
    let i1 ← Array.index_usize a1 c
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let i3 ← lift (core.num.I64.wrapping_mul weight i2)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize sum l
    let a3 ← Array.update a2 c i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_earned::groups::rests::add]: loop 1:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) (weight : Std.I64)
  (x : Slice (Array Std.I32 256#usize)) (l : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => groups.rests.add_loop0_loop0.body weight x l iter1
      sum1)
    (iter, sum)

/-- [rime_earned::groups::rests::add]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.add_loop0.body
  (weight : Std.I64) (x : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let sum1 ←
      groups.rests.add_loop0_loop0 { start := 0#usize, «end» := 256#usize } sum
        weight x l
    ok (cont (iter1, sum1))

/-- [rime_earned::groups::rests::add]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.add_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) (weight : Std.I64)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => groups.rests.add_loop0.body weight x iter1 sum1)
    (iter, sum)

/-- [rime_earned::groups::rests::add]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.add
  (sum : Slice (Array Std.I64 256#usize)) (weight : Std.I64)
  (x : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len sum
  groups.rests.add_loop0 { start := 0#usize, «end» := i } sum weight x

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::spread]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.spread_loop.body
  (self : groups.copies.Source) (z : Std.U32)
  (x : Slice (Array Std.I32 256#usize)) (signers : Slice Std.U32)
  (polys : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a =>
    let i ← Slice.index_usize signers a
    let i1 ← core.num.U32.count_ones i
    let i2 ← lift (UScalar.cast .Usize i1)
    let w ← groups.class.Class.impl.weights self.class i2
    let i3 ← Slice.index_usize signers a
    let i4 ← lift (z &&& i3)
    let i5 ← core.num.U32.count_ones i4
    let inside ← lift (UScalar.cast .Usize i5)
    let i6 ← polys * a
    let i7 ← a + 1#usize
    let i8 ← polys * i7
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I64 256#usize))
        sums { start := i6, «end» := i8 }
    let i9 ← size - 1#usize
    let i10 ← inside - 1#usize
    let a1 ← Array.index_usize w i9
    let i11 ← Array.index_usize a1 i10
    let s1 ← groups.rests.add s i11 x
    let sums1 := index_mut_back s1
    ok (cont (iter1, sums1))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::spread]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.spread_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.copies.Source)
  (z : Std.U32) (x : Slice (Array Std.I32 256#usize)) (signers : Slice Std.U32)
  (sums : Slice (Array Std.I64 256#usize)) (polys : Std.Usize)
  (size : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sums1) => groups.rests.Source.spread_loop.body self z x
      signers polys size iter1 sums1)
    (iter, sums)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::spread]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.spread
  (self : groups.copies.Source) (z : Std.U32)
  (x : Slice (Array Std.I32 256#usize)) (signers : Slice Std.U32)
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let polys := Slice.len x
  let i ← core.num.U32.count_ones z
  let size ← lift (UScalar.cast .Usize i)
  let i1 := Slice.len signers
  groups.rests.Source.spread_loop { start := 0#usize, «end» := i1 } self z x
    signers sums polys size

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_small]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.add_small_loop.body
  (c : groups.class.Class) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize)
  (seeds : groups.copies.Seeds) (signers : Slice Std.U32)
  (more : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 256#usize))
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize)) × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
    × Bool) (Bool × (Slice (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, sums))
  | some a2 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) more
        a2
    let i2 ← 1#u32 <<< i
    let z ← lift (i1 ||| i2)
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (b, s1) ←
      groups.copies.Source.copy
        { «class» := c, sid := a, salt := a1, shapes := v } i seeds z z s
    let v1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref v1
    let sums1 ←
      groups.rests.Source.spread
        { «class» := c, sid := a, salt := a1, shapes := v } z s2 signers sums
    ok (cont (iter1, sums1, v1, good && b))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_small]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.add_small_loop
  (iter : core.ops.range.Range Std.Usize) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (signers : Slice Std.U32) (sums : Slice (Array Std.I64 256#usize))
  (more : alloc.vec.Vec Std.U32)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (good : Bool) :
  Result (Bool × (Slice (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sums1, x1, good1) => groups.rests.Source.add_small_loop.body c
      a a1 v i seeds signers more iter1 sums1 x1 good1)
    (iter, sums, x, good)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_small]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.add_small
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (size : Std.Usize) (signers : Slice Std.U32)
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (Bool × (Slice (Array Std.I64 256#usize)))
  := do
  let i1 ← groups.class.Class.n self.class
  let i2 ← groups.sets.all i1
  let i3 ← 1#u32 <<< i
  let i4 ← lift (i2 ^^^ i3)
  let i5 ← size - 1#usize
  let more ← groups.sets.subsets i4 i5
  let a := Array.repeat 256#usize 0#i32
  let i6 ← groups.class.Class.polys self.class
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i6
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i7 := alloc.vec.Vec.len more
  groups.rests.Source.add_small_loop { start := 0#usize, «end» := i7 }
    self.class self.sid self.salt self.shapes i seeds signers sums more x true

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_windows]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.add_windows_loop.body
  (c : groups.class.Class) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize)
  (seeds : groups.copies.Seeds) (z : Std.U32) (list : alloc.vec.Vec Std.U32)
  (weight : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) (good : Bool)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize)) × Bool × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize)))) (Bool × (Slice (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, sum))
  | some a2 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) list
        a2
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          list a2
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let (b, s1) ←
        groups.copies.Source.copy
          { «class» := c, sid := a, salt := a1, shapes := v } i seeds z i4 s
      let v1 := deref_mut_back s1
      let s2 := alloc.vec.Vec.deref v1
      let sum1 ← groups.rests.add sum weight s2
      ok (cont (iter1, sum1, good && b, v1))
    else ok (cont (iter1, sum, good, x))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_windows]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.add_windows_loop
  (iter : core.ops.range.Range Std.Usize) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (z : Std.U32) (sum : Slice (Array Std.I64 256#usize))
  (list : alloc.vec.Vec Std.U32) (good : Bool) (weight : Std.I64)
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (Bool × (Slice (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sum1, good1, x1) => groups.rests.Source.add_windows_loop.body
      c a a1 v i seeds z list weight iter1 sum1 good1 x1)
    (iter, sum, good, x)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_windows]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.add_windows
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (z : Std.U32) (sum : Slice (Array Std.I64 256#usize)) :
  Result (Bool × (Slice (Array Std.I64 256#usize)))
  := do
  let i1 ← groups.class.Class.h self.class
  let list ← groups.sets.windows z i1
  let i2 ← groups.class.Class.t self.class
  let a ← groups.class.Class.impl.weights self.class i2
  let i3 ← core.num.U32.count_ones z
  let i4 ← lift (UScalar.cast .Usize i3)
  let i5 ← i4 - 1#usize
  let a1 ← Array.index_usize a i5
  let weight ← Array.index_usize a1 0#usize
  let a2 := Array.repeat 256#usize 0#i32
  let i6 := Slice.len sum
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a2 i6
  let x ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i7 := alloc.vec.Vec.len list
  groups.rests.Source.add_windows_loop { start := 0#usize, «end» := i7 }
    self.class self.sid self.salt self.shapes i seeds z sum list true weight x

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_large]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.add_large_loop.body
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (idle : Std.U32) (sum : Slice (Array Std.I64 256#usize)) (part : Std.U32)
  (good : Bool) :
  Result (ControlFlow ((Slice (Array Std.I64 256#usize)) × Std.U32 × Bool)
    (Bool × (Slice (Array Std.I64 256#usize))))
  := do
  if part != 0#u32
  then
    let i1 ← core.num.U32.count_ones part
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← groups.class.Class.small self.class
    let (sum1, good1) ←
      if i2 >= i3
      then
        do
        let i4 ← 1#u32 <<< i
        let i5 ← lift (part ||| i4)
        let (b, sum2) ← groups.rests.Source.add_windows self i seeds i5 sum
        ok (sum2, good && b)
      else ok (sum, good)
    let i4 ← part - 1#u32
    let part1 ← lift (i4 &&& idle)
    ok (cont (sum1, part1, good1))
  else ok (done (good, sum))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_large]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.add_large_loop
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (idle : Std.U32) (sum : Slice (Array Std.I64 256#usize)) (part : Std.U32)
  (good : Bool) :
  Result (Bool × (Slice (Array Std.I64 256#usize)))
  := do
  loop
    (fun (sum1, part1, good1) => groups.rests.Source.add_large_loop.body self i
      seeds idle sum1 part1 good1)
    (sum, part, good)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::add_large]:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[reducible]
def _root_.rime_earned.groups.rests.Source.add_large
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (idle : Std.U32) (sum : Slice (Array Std.I64 256#usize)) :
  Result (Bool × (Slice (Array Std.I64 256#usize)))
  := do
  groups.rests.Source.add_large_loop self i seeds idle sum idle true

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::sums]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.sums_loop0.body
  (c : groups.class.Class) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize)
  (seeds : groups.copies.Seeds) (signers : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool) ((capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some size =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (b, s1) ←
      groups.rests.Source.add_small
        { «class» := c, sid := a, salt := a1, shapes := v } i seeds size
        signers s
    let v1 := deref_mut_back s1
    ok (cont (iter1, v1, good && b))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::sums]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (signers : Slice Std.U32)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (good : Bool) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => groups.rests.Source.sums_loop0.body c a a1 v i
      seeds signers iter1 out1 good1)
    (iter, out, good)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::sums]: loop body 1:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.sums_loop1.body
  (c : groups.class.Class) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize)
  (seeds : groups.copies.Seeds) (signers : Slice Std.U32) (polys : Std.Usize)
  (all : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool) ((capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some a2 =>
    let i1 ← Slice.index_usize signers a2
    let i2 ← lift (all ^^^ i1)
    let i3 ← polys * a2
    let i4 ← a2 + 1#usize
    let i5 ← polys * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 256#usize)) out { start := i3, «end» := i5 }
    let (b, s1) ←
      groups.rests.Source.add_large
        { «class» := c, sid := a, salt := a1, shapes := v } i seeds i2 s
    let v1 := index_mut_back s1
    ok (cont (iter1, v1, good && b))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::sums]: loop 1:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.sums_loop1
  (iter : core.ops.range.Range Std.Usize) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (signers : Slice Std.U32) (polys : Std.Usize) (all : Std.U32)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (good : Bool) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => groups.rests.Source.sums_loop1.body c a a1 v i
      seeds signers polys all iter1 out1 good1)
    (iter, out, good)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::sums]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.sums
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds)
  (signers : Slice Std.U32) :
  Result (Option (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let polys ← groups.class.Class.polys self.class
  let i1 ← groups.class.Class.n self.class
  let all ← groups.sets.all i1
  let a := Array.repeat 256#usize 0#i64
  let i2 := Slice.len signers
  let i3 ← polys * i2
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i3
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let i4 ← groups.class.Class.small self.class
  let i5 ← i4 + 1#usize
  let (out1, good) ←
    groups.rests.Source.sums_loop0 { start := 1#usize, «end» := i5 } 
      self.class self.sid self.salt self.shapes i seeds signers out true
  let i6 := Slice.len signers
  let (out2, good1) ←
    groups.rests.Source.sums_loop1 { start := 0#usize, «end» := i6 } 
      self.class self.sid self.salt self.shapes i seeds signers polys all out1
      good
  if good1
  then ok (some out2)
  else ok none

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::round]: loop body 1:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.round_loop0_loop0.body
  (shift : Std.U32) (bar : Std.I64) (inverse : Std.U128) (lift1 : Std.I64)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let a ← Slice.index_usize sums l
    let i ← Array.index_usize a c
    let i1 ← shift - 1#u32
    let i2 ← bar <<< i1
    let i3 ← lift (core.num.I64.wrapping_add i i2)
    let i4 ← i3 >>> shift
    let i5 ← lift (core.num.I64.wrapping_add i4 lift1)
    let up ← lift (IScalar.hcast .U64 i5)
    let i6 ← lift (core.convert.num.FromU128U64.from up)
    let i7 ← lift (core.num.U128.wrapping_mul i6 inverse)
    let i8 ← i7 >>> 64#i32
    let i9 ← lift (UScalar.hcast .I64 i8)
    let i10 ← 1#i64 <<< 36#i32
    let i11 ← lift (core.num.I64.wrapping_sub i9 i10)
    let (a1, index_mut_back) ← Slice.index_mut_usize sums l
    let a2 ← Array.update a1 c i11
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::round]: loop 1:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.round_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 256#usize)) (shift : Std.U32) (bar : Std.I64)
  (inverse : Std.U128) (lift1 : Std.I64) (l : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sums1) => groups.rests.Source.round_loop0_loop0.body shift bar
      inverse lift1 l iter1 sums1)
    (iter, sums)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::round]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.round_loop0.body
  (shift : Std.U32) (bar : Std.I64) (inverse : Std.U128) (lift1 : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let sums1 ←
      groups.rests.Source.round_loop0_loop0
        { start := 0#usize, «end» := 256#usize } sums shift bar inverse lift1 l
    ok (cont (iter1, sums1))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::round]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.round_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 256#usize)) (shift : Std.U32) (bar : Std.I64)
  (inverse : Std.U128) (lift1 : Std.I64) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sums1) => groups.rests.Source.round_loop0.body shift bar
      inverse lift1 iter1 sums1)
    (iter, sums)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::round]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.round
  (self : groups.copies.Source) (sums : Slice (Array Std.I64 256#usize))
  (shift : Std.U32) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let bar ← groups.class.Class.kappa_bar self.class
  let i ← 1#u128 <<< 64#i32
  let i1 ← lift (IScalar.hcast .U128 bar)
  let inverse ← core.num.U128.div_ceil i i1
  let lift1 ← bar <<< 36#i32
  let i2 := Slice.len sums
  groups.rests.Source.round_loop0 { start := 0#usize, «end» := i2 } sums shift
    bar inverse lift1

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::without]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.without_loop.body
  (others : Slice Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some x =>
    let i ← «from» + x
    let i1 := Slice.len others
    let i2 ← i % i1
    let i3 ← Slice.index_usize others i2
    let i4 ← 1#u32 <<< i3
    let set1 ← lift (set ^^^ i4)
    ok (cont (iter1, set1))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::without]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.without_loop
  (iter : core.ops.range.Range Std.Usize) (others : Slice Std.Usize)
  («from» : Std.Usize) (set : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, set1) => groups.rests.Source.without_loop.body others «from»
      iter1 set1)
    (iter, set)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::without]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.without
  (self : groups.copies.Source) (others : Slice Std.Usize) («from» : Std.Usize)
  :
  Result Std.U32
  := do
  let i ← groups.class.Class.n self.class
  let set ← groups.sets.all i
  let i1 ← groups.class.Class.m self.class
  let i2 ← i1 - 1#usize
  groups.rests.Source.without_loop { start := 0#usize, «end» := i2 } others
    «from» set

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::probes]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.probes_loop.body
  (c : groups.class.Class) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape)
  (others : alloc.vec.Vec Std.Usize) (run : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let s := alloc.vec.Vec.deref others
    let i ← r * run
    let i1 ←
      groups.rests.Source.without
        { «class» := c, sid := a, salt := a1, shapes := v } s i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::probes]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.probes_loop
  (iter : core.ops.range.Range Std.Usize) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (others : alloc.vec.Vec Std.Usize)
  (run : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => groups.rests.Source.probes_loop.body c a a1 v others
      run iter1 out1)
    (iter, out)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::probes]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.probes
  (self : groups.copies.Source) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i1 ← groups.class.Class.n self.class
  let i2 ← groups.sets.all i1
  let i3 ← 1#u32 <<< i
  let i4 ← lift (i2 ^^^ i3)
  let others ← groups.sets.members i4
  let i5 ← groups.class.Class.m self.class
  let run ← i5 - 1#usize
  let i6 ← groups.class.Class.n self.class
  let i7 ← groups.sets.all i6
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) i7
  let i8 := alloc.vec.Vec.len others
  let i9 ← core.num.Usize.div_ceil i8 run
  groups.rests.Source.probes_loop { start := 0#usize, «end» := i9 } self.class
    self.sid self.salt self.shapes others run out

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::drawn]: loop body 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.rests.Source.drawn_loop.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let a1 ← lift (core.num.U32.to_le_bytes i3)
    let s ← lift (Array.to_slice a1)
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    ok (cont (iter1, v2))

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::drawn]: loop 0:
    Source: 'rime-earned/src/groups/rests.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.rests.Source.drawn_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => groups.rests.Source.drawn_loop.body v1 iter1 v2)
    (iter, v)

/-- [rime_earned::groups::rests::{rime_earned::groups::copies::Source}::drawn]:
    Source: 'rime-earned/src/groups/rests.rs' -/
def _root_.rime_earned.groups.rests.Source.drawn
  (self : groups.copies.Source) (i : Std.Usize) (seeds : groups.copies.Seeds) :
  Result (Option (capped.wipe.Wiped (Array Std.U8 64#usize)))
  := do
  let probes ← groups.rests.Source.probes self i
  let i1 ← groups.class.Class.polys self.class
  let i2 ← 1024#usize * i1
  let i3 ← groups.class.Class.n self.class
  let i4 := alloc.vec.Vec.len probes
  let i5 ← i3 + i4
  let i6 ← i2 * i5
  let v := alloc.vec.Vec.with_capacity Std.U8 i6
  let all ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (good, v1) ← groups.copies.Source.put_sums self i seeds all
  let s := alloc.vec.Vec.deref probes
  let o ← groups.rests.Source.sums self i seeds s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if good
    then
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
      let i7 ← groups.rests.WHOLE
      let s2 ← groups.rests.Source.round self s1 i7
      let v2 := deref_mut_back s2
      let i8 := alloc.vec.Vec.len v2
      let i9 ← 256#usize * i8
      let v3 ←
        groups.rests.Source.drawn_loop { start := 0#usize, «end» := i9 } v1 v2
      let s3 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 100#u8, 114#u8, 97#u8, 119#u8, 110#u8 ]))
      let i10 ← groups.draw.hx s3
      let a ← groups.class.Class.digest self.class
      let s4 ← lift (Array.to_slice a)
      let i11 ← groups.draw.Input.part i10 s4
      let s5 ← lift (Array.to_slice self.salt)
      let x ← groups.draw.Input.part i11 s5
      let i12 ← lift (UScalar.cast .U16 i)
      let a1 ← lift (core.num.U16.to_le_bytes i12)
      let s6 ← lift (Array.to_slice a1)
      let i13 ← groups.draw.Input.part x s6
      let s7 := alloc.vec.Vec.deref v3
      let i14 ← groups.draw.Input.part i13 s7
      let w ← groups.draw.Input.secret 64#usize i14
      ok (some w)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (capped.wipe.Wiped (Array Std.U8 64#usize)) residual

end rime_earned
