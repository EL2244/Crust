-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.GroupsDraw
import Rust.RimeEarnedHeld.Funs.GroupsSets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::class::GRID]
    Source: 'rime-earned/src/groups/class.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.class.GRID : Std.U32 := 5#u32

/-- [rime_earned::groups::class::BITS]
    Source: 'rime-earned/src/groups/class.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.class.BITS : Std.U32 := 24#u32

/-- [rime_earned::groups::class::MOST]
    Source: 'rime-earned/src/groups/class.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.class.MOST : Std.Usize := 9#usize

/-- [rime_earned::groups::class::TABLE]
    Source: 'rime-earned/src/groups/class.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.class.TABLE
  :
  Array ((Array Std.Usize 3#usize) × (Array Std.U64 9#usize) × (Array (Array
    Std.I64 3#usize) 2#usize)) 7#usize
  :=
  Array.make 7#usize [
    (Array.make 3#usize [ 7#usize, 10#usize, 2#usize ],
    Array.make 9#usize [
      18520#u64, 18520#u64, 52380#u64, 8728#u64, 0#u64, 0#u64, 0#u64, 0#u64,
      0#u64
      ],
    Array.make 2#usize [
      Array.make 3#usize [ 466034#i64, 0#i64, 0#i64 ],
      Array.make 3#usize [ 699051#i64, 0#i64, 0#i64 ]
      ]), (Array.make 3#usize [ 7#usize, 10#usize, 3#usize ],
    Array.make 9#usize [
      19780#u64, 16220#u64, 18130#u64, 19470#u64, 0#u64, 0#u64, 0#u64, 0#u64,
      0#u64
      ],
    Array.make 2#usize [
      Array.make 3#usize [ 484635#i64, 90956#i64, 118835#i64 ],
      Array.make 3#usize [ 684180#i64, 0#i64, 153005#i64 ]
      ]), (Array.make 3#usize [ 13#usize, 19#usize, 2#usize ],
    Array.make 9#usize [
      54660#u64, 109400#u64, 772900#u64, 515300#u64, 772900#u64, 154600#u64,
      51530#u64, 0#u64, 0#u64
      ],
    Array.make 2#usize [
      Array.make 3#usize [ 133055#i64, 0#i64, 0#i64 ],
      Array.make 3#usize [ 199656#i64, 0#i64, 0#i64 ]
      ]), (Array.make 3#usize [ 13#usize, 19#usize, 3#usize ],
    Array.make 9#usize [
      56690#u64, 93060#u64, 247700#u64, 1101000#u64, 825200#u64, 110100#u64,
      55010#u64, 0#u64, 0#u64
      ],
    Array.make 2#usize [
      Array.make 3#usize [ 136320#i64, 13826#i64, 15738#i64 ],
      Array.make 3#usize [ 190488#i64, 0#i64, 21049#i64 ]
      ]), (Array.make 3#usize [ 17#usize, 25#usize, 3#usize ],
    Array.make 9#usize [
      91680#u64, 201200#u64, 738800#u64, 4969000#u64, 6211000#u64, 1657000#u64,
      2485000#u64, 709800#u64, 29580#u64
      ],
    Array.make 2#usize [
      Array.make 3#usize [ 79107#i64, 6154#i64, 6771#i64 ],
      Array.make 3#usize [ 110274#i64, 0#i64, 9140#i64 ]
      ]), (Array.make 3#usize [ 17#usize, 25#usize, 4#usize ],
    Array.make 9#usize [
      84200#u64, 184800#u64, 678500#u64, 1318000#u64, 6587000#u64, 2635000#u64,
      2635000#u64, 188200#u64, 94090#u64
      ],
    Array.make 2#usize [
      Array.make 3#usize [ 79102#i64, 6155#i64, 6771#i64 ],
      Array.make 3#usize [ 110269#i64, 0#i64, 9141#i64 ]
      ]), (Array.make 3#usize [ 17#usize, 25#usize, 5#usize ],
    Array.make 9#usize [
      79950#u64, 175500#u64, 644200#u64, 1251000#u64, 1399000#u64, 5594000#u64,
      2797000#u64, 799100#u64, 99890#u64
      ],
    Array.make 2#usize [
      Array.make 3#usize [ 79095#i64, 6158#i64, 6771#i64 ],
      Array.make 3#usize [ 110259#i64, 0#i64, 9142#i64 ]
      ])
    ]

/-- [rime_earned::groups::class::{impl core::clone::Clone for rime_earned::groups::class::Class}::clone]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.Insts.CoreCloneClone.clone
  (self : groups.class.Class) : Result groups.class.Class := do
  let r ← params.Row.Insts.CoreCloneClone.clone self.row
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.alpha
  let a1 ←
    core.array.CloneArray.clone (core.clone.CloneArray 9#usize
      (core.clone.CloneArray 3#usize core.clone.CloneI64)) self.weights
  ok { row := r, alpha := a, weights := a1 }

/-- Trait implementation: [rime_earned::groups::class::{impl core::clone::Clone for rime_earned::groups::class::Class}]
    Source: 'rime-earned/src/groups/class.rs' -/
@[reducible]
def _root_.rime_earned.groups.class.Class.Insts.CoreCloneClone : core.clone.Clone
  groups.class.Class := {
  clone := groups.class.Class.Insts.CoreCloneClone.clone
}

/-- [rime_earned::groups::class::line]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.line_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (found : Option ((Array Std.Usize 3#usize) × (Array Std.U64 9#usize) × (Array
  (Array Std.I64 3#usize) 2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option ((Array
    Std.Usize 3#usize) × (Array Std.U64 9#usize) × (Array (Array Std.I64
    3#usize) 2#usize)))) (Option ((Array Std.Usize 3#usize) × (Array Std.U64
    9#usize) × (Array (Array Std.I64 3#usize) 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some x =>
    let («name», _, _) ← Array.index_usize groups.class.TABLE x
    let i ← Array.index_usize «name» 0#usize
    if i = row.t
    then
      let i1 ← Array.index_usize «name» 1#usize
      if i1 = row.n
      then
        let i2 ← Array.index_usize «name» 2#usize
        if i2 = row.h
        then
          let t ← Array.index_usize groups.class.TABLE x
          ok (cont (iter1, some t))
        else ok (cont (iter1, found))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [rime_earned::groups::class::line]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.line_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (found : Option ((Array Std.Usize 3#usize) × (Array Std.U64 9#usize) × (Array
  (Array Std.I64 3#usize) 2#usize))) :
  Result (Option ((Array Std.Usize 3#usize) × (Array Std.U64 9#usize) × (Array
    (Array Std.I64 3#usize) 2#usize)))
  := do
  loop
    (fun (iter1, found1) => groups.class.line_loop.body row iter1 found1)
    (iter, found)

/-- [rime_earned::groups::class::line]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.line
  (row : params.Row) :
  Result (Option ((Array Std.Usize 3#usize) × (Array Std.U64 9#usize) × (Array
    (Array Std.I64 3#usize) 2#usize)))
  := do
  let s ← lift (Array.to_slice groups.class.TABLE)
  let i := Slice.len s
  groups.class.line_loop { start := 0#usize, «end» := i } row none

/-- [rime_earned::groups::class::put]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.put
  (out : alloc.vec.Vec Std.U8) (x : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U64.to_le_bytes x)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::h]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.h (self : groups.class.Class) : Result Std.Usize := do
  ok self.row.h

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::kappa]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.kappa
  (self : groups.class.Class) (z : Std.Usize) : Result Std.I64 := do
  let i ← groups.class.Class.h self
  if z <= i
  then ok 1#i64
  else
    let i1 ← groups.class.Class.h self
    let i2 ← groups.class.Class.h self
    let i3 ← groups.sets.gcd z i2
    let i4 ← i1 / i3
    ok (UScalar.hcast .I64 i4)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::m]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.m (self : groups.class.Class) : Result Std.Usize := do
  params.Row.holders self.row

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::kappa_bar]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.kappa_bar_loop.body
  (self : groups.class.Class) (iter : core.ops.range.Range Std.Usize)
  (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some z =>
    let i ← groups.class.Class.kappa self z
    let i1 ← out * i
    let i2 ← lift (IScalar.hcast .Usize out)
    let i3 ← groups.class.Class.kappa self z
    let i4 ← lift (IScalar.hcast .Usize i3)
    let i5 ← groups.sets.gcd i2 i4
    let i6 ← lift (UScalar.hcast .I64 i5)
    let out1 ← i1 / i6
    ok (cont (iter1, out1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::kappa_bar]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.kappa_bar_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.class.Class)
  (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => groups.class.Class.kappa_bar_loop.body self iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::kappa_bar]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.kappa_bar
  (self : groups.class.Class) : Result Std.I64 := do
  let i ← groups.class.Class.m self
  let i1 ← i + 1#usize
  groups.class.Class.kappa_bar_loop { start := 1#usize, «end» := i1 } self
    1#i64

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::small]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.small
  (self : groups.class.Class) : Result Std.Usize := do
  let i ← groups.class.Class.h self
  if i < 3#usize
  then groups.class.Class.h self
  else ok 3#usize

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::n]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.n (self : groups.class.Class) : Result Std.Usize := do
  ok self.row.n

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::t]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.t (self : groups.class.Class) : Result Std.Usize := do
  ok self.row.t

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::lower]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.lower_loop.body
  (self : groups.class.Class) (z : Std.Usize) (weight : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (left : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some t =>
    let i ← groups.class.Class.kappa self z
    let i1 ← weight * i
    let i2 ← groups.class.Class.m self
    let i3 ← i2 - t
    let i4 ← z - 1#usize
    let i5 ← groups.sets.choose i3 i4
    let i6 ← lift (UScalar.hcast .I64 i5)
    let i7 ← i1 * i6
    let i8 ← Slice.index_usize left t
    let i9 ← i8 - i7
    let s ← Slice.update left t i9
    ok (cont (iter1, s))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::lower]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.lower_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.class.Class)
  (left : Slice Std.I64) (z : Std.Usize) (weight : Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, left1) => groups.class.Class.lower_loop.body self z weight
      iter1 left1)
    (iter, left)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::lower]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.lower
  (self : groups.class.Class) (left : Slice Std.I64) («from» : Std.Usize)
  (z : Std.Usize) (weight : Std.I64) :
  Result (Slice Std.I64)
  := do
  let i := Slice.len left
  groups.class.Class.lower_loop { start := «from», «end» := i } self left z
    weight

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::covered]: loop body 1:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.covered_loop0_loop0.body
  (self : groups.class.Class) (w : Array (Array Std.I64 3#usize) 9#usize)
  (t : Std.Usize) (z : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← z - 1#usize
    let i1 ← j - 1#usize
    let a ← Array.index_usize w i
    let i2 ← Array.index_usize a i1
    let i3 ← t - 1#usize
    let i4 ← j - 1#usize
    let i5 ← groups.sets.choose i3 i4
    let i6 ← groups.class.Class.m self
    let i7 ← i6 - t
    let i8 ← z - j
    let i9 ← groups.sets.choose i7 i8
    let i10 ← i5 * i9
    let i11 ← lift (UScalar.hcast .I64 i10)
    let i12 ← i2 * i11
    let sum1 ← sum + i12
    ok (cont (iter1, sum1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::covered]: loop 1:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.covered_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : groups.class.Class)
  (w : Array (Array Std.I64 3#usize) 9#usize) (t : Std.Usize) (sum : Std.I64)
  (z : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => groups.class.Class.covered_loop0_loop0.body self w t
      z iter1 sum1)
    (iter, sum)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::covered]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.covered_loop0.body
  (self : groups.class.Class) (w : Array (Array Std.I64 3#usize) 9#usize)
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some z =>
    let i ← z + 1#usize
    let sum1 ←
      groups.class.Class.covered_loop0_loop0 { start := 2#usize, «end» := i }
        self w t sum z
    ok (cont (iter1, sum1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::covered]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.covered_loop0
  (iter : core.ops.range.Range Std.Usize) (self : groups.class.Class)
  (w : Array (Array Std.I64 3#usize) 9#usize) (t : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => groups.class.Class.covered_loop0.body self w t iter1
      sum1)
    (iter, sum)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::covered]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.covered
  (self : groups.class.Class) (w : Array (Array Std.I64 3#usize) 9#usize)
  (t : Std.Usize) :
  Result Std.I64
  := do
  let i ← groups.class.Class.small self
  let i1 ← i + 1#usize
  groups.class.Class.covered_loop0 { start := 2#usize, «end» := i1 } self w t
    0#i64

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::solve]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.solve_loop0.body
  (r : params.Row) (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize) (unit : Std.I64)
  (w : Array (Array Std.I64 3#usize) 9#usize)
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some t =>
    let i ← unit <<< groups.class.BITS
    let i1 ← lift (UScalar.hcast .I64 t)
    let i2 ← i / i1
    let i3 ←
      groups.class.Class.covered { row := r, alpha := a, weights := a1 } w t
    let whole ← i2 - i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        left t
    let left1 := index_mut_back whole
    ok (cont (iter1, left1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::solve]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.solve_loop0
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize) (unit : Std.I64)
  (w : Array (Array Std.I64 3#usize) 9#usize) (left : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, left1) => groups.class.Class.solve_loop0.body r a a1 unit w
      iter1 left1)
    (iter, left)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::solve]: loop body 1:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.solve_loop1.body
  (r : params.Row) (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize) (m : Std.Usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.I64 3#usize) 9#usize) (left : alloc.vec.Vec Std.I64)
  (off : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    3#usize) 9#usize) × (alloc.vec.Vec Std.I64) × Std.I64) ((Array (Array
    Std.I64 3#usize) 9#usize) × (alloc.vec.Vec Std.I64) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, left, off))
  | some z =>
    let i ← m - z
    let i1 ← i + 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) left
        i1
    let i3 ← groups.class.Class.kappa { row := r, alpha := a, weights := a1 } z
    let i4 ← z - 1#usize
    let (a2, index_mut_back) ← Array.index_mut_usize w i4
    let i5 ← i2 / i3
    let a3 ← Array.update a2 0#usize i5
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut left)
    let i6 ← z - 1#usize
    let w1 := index_mut_back a3
    let a4 ← Array.index_usize w1 i6
    let i7 ← Array.index_usize a4 0#usize
    let s1 ←
      groups.class.Class.lower { row := r, alpha := a, weights := a1 } s «from»
        z i7
    let i8 ← groups.class.Class.small { row := r, alpha := a, weights := a1 }
    if z > i8
    then
      let i9 ← z - 1#usize
      let a5 ← Array.index_usize w1 i9
      let i10 ← Array.index_usize a5 0#usize
      let i11 ← 1#i64 <<< groups.class.BITS
      let i12 ← i11 - 1#i64
      let i13 ← lift (i10 &&& i12)
      let off1 ← lift (off ||| i13)
      let left1 := deref_mut_back s1
      ok (cont (iter1, w1, left1, off1))
    else let left1 := deref_mut_back s1
         ok (cont (iter1, w1, left1, off))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::solve]: loop 1:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.solve_loop1
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize) (m : Std.Usize)
  (w : Array (Array Std.I64 3#usize) 9#usize) («from» : Std.Usize)
  (left : alloc.vec.Vec Std.I64) (off : Std.I64) :
  Result ((Array (Array Std.I64 3#usize) 9#usize) × (alloc.vec.Vec Std.I64) ×
    Std.I64)
  := do
  loop
    (fun (iter1, w1, left1, off1) => groups.class.Class.solve_loop1.body r a a1
      m «from» iter1 w1 left1 off1)
    (iter, w, left, off)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::solve]: loop body 2:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.solve_loop2.body
  (left : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (off : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) left
        t
    let off1 ← lift (off ||| i)
    ok (cont (iter1, off1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::solve]: loop 2:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.solve_loop2
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Std.I64)
  (off : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, off1) => groups.class.Class.solve_loop2.body left iter1 off1)
    (iter, off)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::solve]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.solve
  (self : groups.class.Class) (size : Std.Usize) (many : Array Std.I64 3#usize)
  :
  Result (Option (Array (Array Std.I64 3#usize) 9#usize))
  := do
  let m ← groups.class.Class.m self
  let i ← params.Row.den self.row
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← groups.class.Class.kappa_bar self
  let unit ← i1 * i2
  let a := Array.repeat 3#usize 0#i64
  let w := Array.repeat 9#usize a
  let i3 ← Array.index_usize many 0#usize
  let i4 ← i3 * unit
  let (a1, index_mut_back) ← Array.index_mut_usize w 1#usize
  let a2 ← Array.update a1 1#usize i4
  let i5 ← Array.index_usize many 1#usize
  let i6 ← i5 * unit
  let w1 := index_mut_back a2
  let (a3, index_mut_back1) ← Array.index_mut_usize w1 2#usize
  let a4 ← Array.update a3 1#usize i6
  let i7 ← Array.index_usize many 2#usize
  let i8 ← i7 * unit
  let w2 := index_mut_back1 a4
  let (a5, index_mut_back2) ← Array.index_mut_usize w2 2#usize
  let a6 ← Array.update a5 2#usize i8
  let i9 ← groups.class.Class.t self
  let i10 ← size - i9
  let «from» ← i10 + 1#usize
  let i11 ← m + 1#usize
  let left ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i11
  let i12 ← m + 1#usize
  let a7 := index_mut_back2 a6
  let left1 ←
    groups.class.Class.solve_loop0 { start := «from», «end» := i12 } 
      self.row self.alpha self.weights unit a7 left
  let i13 ← groups.class.Class.n self
  let i14 ← i13 - size
  let i15 ← i14 + 2#usize
  let (w3, left2, off) ←
    groups.class.Class.solve_loop1 { start := 1#usize, «end» := i15 } 
      self.row self.alpha self.weights m a7 «from» left1 0#i64
  let i16 ← m + 1#usize
  let off1 ←
    groups.class.Class.solve_loop2 { start := «from», «end» := i16 } left2 off
  if off1 = 0#i64
  then ok (some w3)
  else ok none

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::of]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.of
  (row : params.Row) : Result (Option groups.class.Class) := do
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Kind.Insts.CoreCmpPartialEqKind
      row.kind params.Kind.Groups
  if b
  then ok none
  else
    let o ← groups.class.line row
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r ← params.Row.Insts.CoreCloneClone.clone row
      let (_, a, a1) := val
      let a2 := Array.repeat 3#usize 0#i64
      let a3 := Array.repeat 9#usize a2
      let a4 := Array.repeat 2#usize a3
      let a5 ← Array.index_usize a1 0#usize
      let o1 ←
        groups.class.Class.solve { row := r, alpha := a, weights := a4 } 
          row.t a5
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a6 ← Array.index_usize a1 1#usize
        let o2 ←
          groups.class.Class.solve { row := r, alpha := a, weights := a4 }
            row.n a6
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (some
            {
              row := r,
              alpha := a,
              weights := (Array.make 2#usize [ val1, val2 ])
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            groups.class.Class residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          groups.class.Class residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        groups.class.Class residual

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::l]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.l (self : groups.class.Class) : Result Std.Usize := do
  params.Row.l1 self.row

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::polys]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.polys
  (self : groups.class.Class) : Result Std.Usize := do
  params.Row.both self.row

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::seeds]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.seeds
  (self : groups.class.Class) : Result Std.Usize := do
  let i ← groups.class.Class.n self
  let i1 ← i - 1#usize
  let i2 ← groups.class.Class.h self
  let i3 ← i2 - 1#usize
  groups.sets.choose i1 i3

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::weights]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.impl.weights
  (self : groups.class.Class) (size : Std.Usize) :
  Result (Array (Array Std.I64 3#usize) 9#usize)
  := do
  let i ← groups.class.Class.t self
  let i1 ← lift (core.convert.num.FromUsizeBool.from (size != i))
  Array.index_usize self.weights i1

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::steps]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.steps_loop.body
  (a : Array Std.U64 9#usize) (z : Std.Usize) (widths : Array Std.U64 2#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2#usize)) (Array Std.U64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← z - 1#usize
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize widths p
    let i3 ← i1 * i2
    let i4 ← Array.index_usize widths p
    let i5 ← i3 * i4
    let i6 ← lift (core.convert.num.FromU128U64.from i5)
    let i7 ← 2#u32 * groups.class.GRID
    let whole ← i6 <<< i7
    let i8 ← core.num.U128.div_ceil whole 1000000000#u128
    let i9 ← lift (UScalar.cast .U64 i8)
    let a1 ← Array.update out p i9
    ok (cont (iter1, a1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::steps]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.steps_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 9#usize)
  (z : Std.Usize) (widths : Array Std.U64 2#usize)
  (out : Array Std.U64 2#usize) :
  Result (Array Std.U64 2#usize)
  := do
  loop
    (fun (iter1, out1) => groups.class.Class.steps_loop.body a z widths iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::steps]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.steps
  (self : groups.class.Class) (z : Std.Usize) :
  Result (Array Std.U64 2#usize)
  := do
  let out := Array.repeat 2#usize 0#u64
  groups.class.Class.steps_loop { start := 0#usize, «end» := 2#usize }
    self.alpha z (Array.make 2#usize [ self.row.p1, self.row.p2 ]) out

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::shape]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.shape
  (self : groups.class.Class) (steps : Array Std.U64 2#usize) :
  Result gauss.Shape
  := do
  let i ← Array.index_usize steps 0#usize
  let i1 ← Array.index_usize steps 1#usize
  let i2 ← groups.class.Class.l self
  let i3 ← groups.class.Class.polys self
  let i4 ← groups.class.Class.l self
  let i5 ← i3 - i4
  gauss.Shape.new (i, 1#u64) (i1, 1#u64) i2 i5

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::put_size]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.put_size_loop.body
  (self : groups.class.Class) (z : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← x / 3#usize
    let i1 ← z - 1#usize
    let _ ← Array.index_usize self.weights i
    let i2 ← x % 3#usize
    let a ← Array.index_usize self.weights i
    let _ ← Array.index_usize a i1
    let a1 ← Array.index_usize self.weights i
    let a2 ← Array.index_usize a1 i1
    let i3 ← Array.index_usize a2 i2
    let i4 ← lift (IScalar.hcast .U64 i3)
    let out1 ← groups.class.put out i4
    ok (cont (iter1, out1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::put_size]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.put_size_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.class.Class)
  (z : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => groups.class.Class.put_size_loop.body self z iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::put_size]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.put_size
  (self : groups.class.Class) (z : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← groups.class.Class.steps self z
  let i ← Array.index_usize a 0#usize
  let out1 ← groups.class.put out i
  let a1 ← groups.class.Class.steps self z
  let i1 ← Array.index_usize a1 1#usize
  let out2 ← groups.class.put out1 i1
  groups.class.Class.put_size_loop { start := 0#usize, «end» := 6#usize } self
    z out2

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::numbers]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.numbers_loop0.body
  (a : Array Std.U64 9#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some z =>
    let i ← Array.index_usize a z
    let out1 ← groups.class.put out i
    ok (cont (iter1, out1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::numbers]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.numbers_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 9#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => groups.class.Class.numbers_loop0.body a iter1 out1)
    (iter, out)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::numbers]: loop body 1:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.numbers_loop1.body
  (a : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← 3#usize * groups.class.MOST
    let i1 ← x / i
    let i2 ← x / 3#usize
    let i3 ← i2 % groups.class.MOST
    let _ ← Array.index_usize a i1
    let i4 ← x % 3#usize
    let a1 ← Array.index_usize a i1
    let _ ← Array.index_usize a1 i3
    let a2 ← Array.index_usize a i1
    let a3 ← Array.index_usize a2 i3
    let i5 ← Array.index_usize a3 i4
    let i6 ← lift (IScalar.hcast .U64 i5)
    let out1 ← groups.class.put out i6
    ok (cont (iter1, out1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::numbers]: loop 1:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.numbers_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => groups.class.Class.numbers_loop1.body a iter1 out1)
    (iter, out)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::numbers]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.numbers
  (self : groups.class.Class) : Result (alloc.vec.Vec Std.U8) := do
  let out ← params.Row.record self.row
  let out1 ←
    groups.class.Class.numbers_loop0
      { start := 0#usize, «end» := groups.class.MOST } self.alpha out
  let i ← 6#usize * groups.class.MOST
  groups.class.Class.numbers_loop1 { start := 0#usize, «end» := i }
    self.weights out1

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::digest]: loop body 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.class.Class.digest_loop.body
  (self : groups.class.Class) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some z =>
    let numbers1 ← groups.class.Class.put_size self z numbers
    ok (cont (iter1, numbers1))

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::digest]: loop 0:
    Source: 'rime-earned/src/groups/class.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.class.Class.digest_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.class.Class)
  (numbers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, numbers1) => groups.class.Class.digest_loop.body self iter1
      numbers1)
    (iter, numbers)

/-- [rime_earned::groups::class::{rime_earned::groups::class::Class}::digest]:
    Source: 'rime-earned/src/groups/class.rs' -/
def _root_.rime_earned.groups.class.Class.digest
  (self : groups.class.Class) : Result (Array Std.U8 64#usize) := do
  let i ← groups.class.Class.h self
  let i1 ← lift (UScalar.cast .U64 i)
  let numbers ← groups.class.put (alloc.vec.Vec.new Std.U8) i1
  let i2 ← prime.PRIME
  let i3 ← lift (core.convert.num.FromU64U32.from i2)
  let numbers1 ← groups.class.put numbers i3
  let i4 ← groups.class.Class.m self
  let i5 ← i4 + 1#usize
  let numbers2 ←
    groups.class.Class.digest_loop { start := 1#usize, «end» := i5 } self
      numbers1
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 108#u8, 97#u8, 115#u8, 115#u8 ]))
  let i6 ← groups.draw.hx s
  let v ← params.Row.record self.row
  let s1 := alloc.vec.Vec.deref v
  let i7 ← groups.draw.Input.part i6 s1
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i8 ← groups.draw.Input.part i7 s2
  let s3 := alloc.vec.Vec.deref numbers2
  let i9 ← groups.draw.Input.part i8 s3
  groups.draw.Input.public i9

end rime_earned
