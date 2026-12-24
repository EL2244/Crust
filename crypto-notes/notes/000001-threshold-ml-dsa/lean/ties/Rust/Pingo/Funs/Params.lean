-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::params::{pingo::params::Row}::actives]: loop body 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop_body]
def _root_.pingo.params.Row.actives_loop.body
  (i : Std.Usize) (turn : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i1 ← turn + a
    let i2 ← i1 % i
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [pingo::params::{pingo::params::Row}::actives]: loop 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop]
def _root_.pingo.params.Row.actives_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (turn : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => params.Row.actives_loop.body i turn iter1 out1)
    (iter, out)

/-- [pingo::params::{pingo::params::Row}::actives]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Row.actives
  (self : params.Row) (turn : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize self.active
  params.Row.actives_loop { start := 0#usize, «end» := self.active } 
    self.t turn out

/-- [pingo::params::{pingo::params::Row}::turns]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Row.turns (self : params.Row) : Result Std.Usize := do
  if self.active = self.t
  then ok 1#usize
  else ok self.t

/-- [pingo::params::Q]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.Q : Std.I64 := 8380417#i64

/-- [pingo::params::FORMAT]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.FORMAT : glaze.params.Format := glaze.params.Format.MlDsa65

/-- [pingo::params::SCORE_BITS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.SCORE_BITS : Std.Usize := 13#usize

/-- [pingo::params::KAPPA]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.KAPPA : Std.Usize := 128#usize

/-- [pingo::params::DIM]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.DIM : Std.Usize := 257#usize

/-- [pingo::params::DIRECTION_BITS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.DIRECTION_BITS : Std.U32 := 13#u32

/-- [pingo::params::RANK_BITS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.RANK_BITS : Std.U32 := 32#u32

/-- [pingo::params::TAILS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.TAILS : Result (Array Std.U64 16#usize) := do
  let i ← 1#u64 <<< 32#i32
  let i1 ← 3#u64 <<< 30#i32
  let i2 ← 1#u64 <<< 31#i32
  let i3 ← 3#u64 <<< 29#i32
  let i4 ← 1#u64 <<< 30#i32
  let i5 ← 5#u64 <<< 27#i32
  let i6 ← 3#u64 <<< 27#i32
  let i7 ← 3#u64 <<< 26#i32
  let i8 ← 3#u64 <<< 25#i32
  let i9 ← 5#u64 <<< 23#i32
  let i10 ← 1#u64 <<< 24#i32
  let i11 ← 1#u64 <<< 22#i32
  let i12 ← 1#u64 <<< 19#i32
  let i13 ← 1#u64 <<< 15#i32
  let i14 ← 1#u64 <<< 9#i32
  ok
    (Array.make 16#usize [
      i, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, 1#u64
      ])

/-- [pingo::params::SHELLS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.SHELLS : Std.Usize := 16#usize

/-- [pingo::params::RADIUS_BITS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.RADIUS_BITS : Std.U32 := 12#u32

/-- [pingo::params::KAPPA_SIZE]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.KAPPA_SIZE : Std.U8 := 14#u8

/-- [pingo::params::{pingo::params::Derived}::in_window]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Derived.in_window
  (self : params.Derived) (v : Std.U32) : Result Bool := do
  let i ← 1#u32 <<< params.SCORE_BITS
  let v1 ← v % i
  let i1 ← lift (UScalar.cast .U32 self.low)
  if i1 <= v1
  then let i2 ← lift (UScalar.cast .U32 self.high)
       ok (v1 < i2)
  else ok false

/-- [pingo::params::at::SQUARES]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.SQUARES : Std.Usize := 292#usize

/-- [pingo::params::at::GAP]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.GAP : Std.Usize := 277#usize

/-- [pingo::params::at::PRODUCT]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.PRODUCT : Std.Usize := 276#usize

/-- [pingo::params::at::PAD]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.PAD : Std.Usize := 275#usize

/-- [pingo::params::at::RADIUS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.RADIUS : Std.Usize := 274#usize

/-- [pingo::params::at::U]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.U : Std.Usize := 257#usize

/-- [pingo::params::sizes]: loop body 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop_body]
def _root_.pingo.params.sizes_loop0.body
  (out : Array Std.U8 311#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 311#usize) × Std.Usize) (Array Std.U8
    311#usize))
  := do
  if i < params.DIM
  then let a ← Array.update out i 9#u8
       let i1 ← i + 1#usize
       ok (cont (a, i1))
  else ok (done out)

/-- [pingo::params::sizes]: loop 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop]
def _root_.pingo.params.sizes_loop0
  (out : Array Std.U8 311#usize) (i : Std.Usize) :
  Result (Array Std.U8 311#usize)
  := do
  loop
    (fun (out1, i1) => params.sizes_loop0.body out1 i1)
    (out, i)

/-- [pingo::params::sizes]: loop body 1:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop_body]
def _root_.pingo.params.sizes_loop1.body
  (squares1 : Array Std.U8 19#usize) (out : Array Std.U8 311#usize)
  (j : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 311#usize) × Std.Usize) (Array Std.U8
    311#usize))
  := do
  if j < 19#usize
  then
    let i ← Array.index_usize squares1 j
    let i1 ← params.at.SQUARES + j
    let a ← Array.update out i1 i
    let j1 ← j + 1#usize
    ok (cont (a, j1))
  else ok (done out)

/-- [pingo::params::sizes]: loop 1:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop]
def _root_.pingo.params.sizes_loop1
  (out : Array Std.U8 311#usize) (squares1 : Array Std.U8 19#usize)
  (j : Std.Usize) :
  Result (Array Std.U8 311#usize)
  := do
  loop
    (fun (out1, j1) => params.sizes_loop1.body squares1 out1 j1)
    (out, j)

/-- [pingo::params::sizes]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.sizes : Result (Array Std.U8 311#usize) := do
  let out := Array.repeat 311#usize 0#u8
  let out1 ← params.sizes_loop0 out 0#usize
  let out2 ← Array.update out1 params.at.U 31#u8
  let out3 ← Array.update out2 params.at.RADIUS 15#u8
  let out4 ← Array.update out3 params.at.PAD 19#u8
  let out5 ← Array.update out4 params.at.PRODUCT 57#u8
  let a ← Array.update out5 params.at.GAP 63#u8
  params.sizes_loop1 a
    (Array.make 19#usize [
      9#u8, 9#u8, 9#u8, 31#u8, 16#u8, 16#u8, 16#u8, 15#u8, 15#u8, 15#u8, 11#u8,
      11#u8, 11#u8, 11#u8, 11#u8, 11#u8, 63#u8, 32#u8, 33#u8
      ]) 0#usize

/-- [pingo::params::SIZES]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.SIZES : Result (Array Std.U8 311#usize) := params.sizes

/-- [pingo::params::FOLD]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.FOLD : Std.Usize := 19#usize

/-- [pingo::params::L]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.L : Result Std.Usize := glaze.params.Format.l params.FORMAT

/-- [pingo::params::K]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.K : Result Std.Usize := glaze.params.Format.k params.FORMAT

/-- [pingo::params::CELL]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.CELL : Std.I64 := 8184#i64

/-- [pingo::params::TAU]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.TAU : Result Std.Usize := glaze.params.Format.tau params.FORMAT

/-- [pingo::params::ROTATION_BITS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.ROTATION_BITS : Std.U32 := 24#u32

/-- [pingo::params::STEP_BITS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.STEP_BITS : Std.U32 := 43#u32

/-- [pingo::params::ENDS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.ENDS : Array Std.I64 16#usize :=
  Array.make 16#usize [
    63636#i64, 65579#i64, 66504#i64, 67542#i64, 68525#i64, 69432#i64,
    70491#i64, 71416#i64, 72454#i64, 73427#i64, 74743#i64, 76474#i64,
    78477#i64, 81068#i64, 84377#i64, 98377#i64
    ]

/-- [pingo::params::MOST_ATTEMPTS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.MOST_ATTEMPTS : Result Std.Usize := 1#usize <<< 16#i32

/-- [pingo::params::MOST_SIGNERS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.MOST_SIGNERS : Std.Usize := 17#usize

/-- [pingo::params::LEAF]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.LEAF : Std.Usize := 258#usize

/-- [pingo::params::LATER]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.LATER : Std.Usize := 53#usize

/-- [pingo::params::ENTRIES]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.ENTRIES : Result Std.Usize := params.LEAF + params.LATER

/-- [pingo::params::at::WRAP]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.WRAP : Std.Usize := 258#usize

/-- [pingo::params::at::SHELL]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.SHELL : Std.Usize := 259#usize

/-- [pingo::params::at::HALVES]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.HALVES : Std.Usize := 278#usize

/-- [pingo::params::at::CARRY]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible] def _root_.pingo.params.at.CARRY : Std.Usize := 291#usize

/-- [pingo::params::centre]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.centre (i : Std.Usize) : Result Std.I128 := do
  if i = params.at.U
  then let i1 ← params.RANK_BITS - 1#u32
       1#i128 <<< i1
  else
    if i = params.at.RADIUS
    then 1#i128 <<< 16#i32
    else
      if i = params.at.PAD
      then 1#i128 <<< 19#i32
      else if i = params.at.CARRY
           then ok 1#i128
           else ok 0#i128

/-- [pingo::params::{impl core::clone::Clone for pingo::params::Row}::clone]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Row.Insts.CoreCloneClone.clone
  (self : params.Row) : Result params.Row := do
  ok self

/-- Trait implementation: [pingo::params::{impl core::clone::Clone for pingo::params::Row}]
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
def _root_.pingo.params.Row.Insts.CoreCloneClone : core.clone.Clone params.Row := {
  clone := params.Row.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::params::{impl core::marker::Copy for pingo::params::Row}]
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
def _root_.pingo.params.Row.Insts.CoreMarkerCopy : core.marker.Copy params.Row := {
  cloneInst := params.Row.Insts.CoreCloneClone
}

/-- Trait implementation: [pingo::params::{impl core::marker::StructuralPartialEq for pingo::params::Row}]
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
def _root_.pingo.params.Row.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Row := {
}

/-- [pingo::params::{impl core::cmp::PartialEq<pingo::params::Row> for pingo::params::Row}::eq]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Row.Insts.CoreCmpPartialEqRow.eq
  (self : params.Row) (other : params.Row) : Result Bool := do
  if self.dev1 = other.dev1
  then
    if self.dev2 = other.dev2
    then
      if self.b = other.b
      then
        if self.level = other.level
        then
          if self.t = other.t
          then
            if self.n = other.n
            then
              if self.f = other.f
              then
                if self.active = other.active
                then ok (self.chain = other.chain)
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [pingo::params::{impl core::cmp::PartialEq<pingo::params::Row> for pingo::params::Row}]
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
impl_def params.Row.Insts.CoreCmpPartialEqRow : core.cmp.PartialEq params.Row
  params.Row := {
  eq := params.Row.Insts.CoreCmpPartialEqRow.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Row.Insts.CoreCmpPartialEqRow
}

/-- [pingo::params::{impl core::cmp::Eq for pingo::params::Row}::assert_fields_are_eq]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Row.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Row) : Result Unit := do
  ok ()

/-- Trait implementation: [pingo::params::{impl core::cmp::Eq for pingo::params::Row}]
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
def _root_.pingo.params.Row.Insts.CoreCmpEq : core.cmp.Eq params.Row := {
  partialEqInst := params.Row.Insts.CoreCmpPartialEqRow
  assert_fields_are_eq := params.Row.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [pingo::params::ROWS]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.ROWS : Array params.Row 10#usize :=
  Array.make 10#usize [
    {
      t := 5#usize,
      n := 5#usize,
      f := 2#usize,
      active := 3#usize,
      dev1 := 115000#i64,
      dev2 := 20250#i64,
      b := 658#i64,
      level := 107#i64,
      chain := 12#usize
    },
    {
      t := 5#usize,
      n := 7#usize,
      f := 2#usize,
      active := 3#usize,
      dev1 := 115000#i64,
      dev2 := 20250#i64,
      b := 696#i64,
      level := 114#i64,
      chain := 12#usize
    },
    {
      t := 5#usize,
      n := 7#usize,
      f := 2#usize,
      active := 5#usize,
      dev1 := 115000#i64,
      dev2 := 20250#i64,
      b := 427#i64,
      level := 90#i64,
      chain := 12#usize
    },
    {
      t := 5#usize,
      n := 9#usize,
      f := 2#usize,
      active := 3#usize,
      dev1 := 115000#i64,
      dev2 := 20250#i64,
      b := 716#i64,
      level := 117#i64,
      chain := 12#usize
    },
    {
      t := 7#usize,
      n := 10#usize,
      f := 3#usize,
      active := 4#usize,
      dev1 := 117500#i64,
      dev2 := 20750#i64,
      b := 845#i64,
      level := 160#i64,
      chain := 14#usize
    },
    {
      t := 7#usize,
      n := 10#usize,
      f := 3#usize,
      active := 7#usize,
      dev1 := 115000#i64,
      dev2 := 20250#i64,
      b := 460#i64,
      level := 115#i64,
      chain := 12#usize
    },
    {
      t := 9#usize,
      n := 13#usize,
      f := 4#usize,
      active := 7#usize,
      dev1 := 117500#i64,
      dev2 := 20750#i64,
      b := 616#i64,
      level := 154#i64,
      chain := 13#usize
    },
    {
      t := 9#usize,
      n := 13#usize,
      f := 4#usize,
      active := 9#usize,
      dev1 := 117500#i64,
      dev2 := 20500#i64,
      b := 475#i64,
      level := 135#i64,
      chain := 13#usize
    },
    {
      t := 13#usize,
      n := 19#usize,
      f := 6#usize,
      active := 13#usize,
      dev1 := 117500#i64,
      dev2 := 21250#i64,
      b := 495#i64,
      level := 169#i64,
      chain := 14#usize
    },
    {
      t := 17#usize,
      n := 25#usize,
      f := 8#usize,
      active := 17#usize,
      dev1 := 117500#i64,
      dev2 := 21750#i64,
      b := 516#i64,
      level := 202#i64,
      chain := 15#usize
    }
    ]

/-- [pingo::params::row]: loop body 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop_body]
def _root_.pingo.params.row_loop.body
  (t : Std.Usize) (n : Std.Usize) (active : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let r ← Array.index_usize params.ROWS i
    if r.t = t
    then
      let r1 ← Array.index_usize params.ROWS i
      if r1.n = n
      then
        let r2 ← Array.index_usize params.ROWS i
        if r2.active = active
        then let r3 ← Array.index_usize params.ROWS i
             ok (done (some r3))
        else ok (cont iter1)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [pingo::params::row]: loop 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop]
def _root_.pingo.params.row_loop
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (n : Std.Usize)
  (active : Std.Usize) :
  Result (Option params.Row)
  := do
  loop
    (fun iter1 => params.row_loop.body t n active iter1)
    iter

/-- [pingo::params::row]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.row
  (t : Std.Usize) (n : Std.Usize) (active : Std.Usize) :
  Result (Option params.Row)
  := do
  let s ← lift (Array.to_slice params.ROWS)
  let i := Slice.len s
  params.row_loop { start := 0#usize, «end» := i } t n active

/-- [pingo::params::choose]: loop body 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop_body]
def _root_.pingo.params.choose_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← n - j
    let i1 ← out * i
    let i2 ← j + 1#usize
    let out1 ← i1 / i2
    ok (cont (iter1, out1))

/-- [pingo::params::choose]: loop 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop]
def _root_.pingo.params.choose_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => params.choose_loop.body n iter1 out1)
    (iter, out)

/-- [pingo::params::choose]:
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
def _root_.pingo.params.choose (n : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  params.choose_loop { start := 0#usize, «end» := k } n 1#usize

/-- [pingo::params::{pingo::params::Row}::bytes]: loop body 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop_body]
def _root_.pingo.params.Row.bytes_loop.body
  (all : Array Std.I64 9#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 72#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    72#usize)) (Array Std.U8 72#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i1, «end» := i3 }
    let i4 ← Array.index_usize all i
    let a ← lift (core.num.I64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [pingo::params::{pingo::params::Row}::bytes]: loop 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop]
def _root_.pingo.params.Row.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (all : Array Std.I64 9#usize)
  (out : Array Std.U8 72#usize) :
  Result (Array Std.U8 72#usize)
  := do
  loop
    (fun (iter1, out1) => params.Row.bytes_loop.body all iter1 out1)
    (iter, out)

/-- [pingo::params::{pingo::params::Row}::bytes]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Row.bytes (self : params.Row) : Result (Array Std.U8 72#usize) := do
  let i ← lift (UScalar.hcast .I64 self.t)
  let i1 ← lift (UScalar.hcast .I64 self.n)
  let i2 ← lift (UScalar.hcast .I64 self.f)
  let i3 ← lift (UScalar.hcast .I64 self.active)
  let i4 ← lift (UScalar.hcast .I64 self.chain)
  let out := Array.repeat 72#usize 0#u8
  params.Row.bytes_loop { start := 0#usize, «end» := 9#usize }
    (Array.make 9#usize [
      i, i1, i2, i3, self.dev1, self.dev2, self.b, self.level, i4
      ]) out

/-- [pingo::params::LN2_WIDE]
    Source: 'glaze/shared/src/params.rs' -/
@[global_simps, irreducible]
def _root_.pingo.params.LN2_WIDE : Std.I128 := 58966440806378323534486035691038621100#i128

/-- [pingo::params::{impl core::clone::Clone for pingo::params::Derived}::clone]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Derived.Insts.CoreCloneClone.clone
  (self : params.Derived) : Result params.Derived := do
  ok self

/-- Trait implementation: [pingo::params::{impl core::clone::Clone for pingo::params::Derived}]
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
def _root_.pingo.params.Derived.Insts.CoreCloneClone : core.clone.Clone params.Derived := {
  clone := params.Derived.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::params::{impl core::marker::Copy for pingo::params::Derived}]
    Source: 'glaze/shared/src/params.rs' -/
@[reducible]
def _root_.pingo.params.Derived.Insts.CoreMarkerCopy : core.marker.Copy params.Derived := {
  cloneInst := params.Derived.Insts.CoreCloneClone
}

/-- [pingo::params::steps]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.steps (hundredths : Std.I64) : Result Std.U16 := do
  let i ← lift (IScalar.cast .I128 hundredths)
  let i1 ← 256#i128 * i
  let i2 ← 1#i128 <<< 100#i32
  let i3 ← params.LN2_WIDE >>> 26#i32
  let i4 ← 100#i128 * i3
  let i5 ← glaze.fixed.mul_div i1 i2 i4
  let i6 ← i5 + 1#i128
  ok (IScalar.hcast .U16 i6)

/-- [pingo::params::derive]: loop body 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop_body]
def _root_.pingo.params.derive_loop.body
  (sets : Std.U64) (e : Std.U32) : Result (ControlFlow Std.U32 Std.U32) := do
  let i ← 2#u32 * e
  let i1 ← 10000#u64 <<< i
  let i2 ← 2574#u64 * 2574#u64
  let i3 ← i2 * sets
  if i1 <= i3
  then let e1 ← e + 1#u32
       ok (cont e1)
  else ok (done e)

/-- [pingo::params::derive]: loop 0:
    Source: 'glaze/shared/src/params.rs' -/
@[rust_loop]
def _root_.pingo.params.derive_loop (sets : Std.U64) (e : Std.U32) : Result Std.U32 := do
  loop
    (fun e1 => params.derive_loop.body sets e1)
    e

/-- [pingo::params::derive]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.derive (row : params.Row) : Result params.Derived := do
  let i ← 1#i128 <<< 110#i32
  let i1 ← 1#i128 <<< 102#i32
  let scale ← glaze.fixed.mul_div i i1 params.LN2_WIDE
  let i2 ← lift (IScalar.cast .I128 row.b)
  let i3 ← scale * i2
  let i4 ← i3 / 10000#i128
  let i5 ← i4 >>> 64#i32
  let b ← lift (IScalar.cast .I64 i5)
  let i6 ← lift (IScalar.cast .I128 b)
  let i7 ← lift (IScalar.cast .I128 b)
  let b2 ← i6 * i7
  let low ← params.steps row.level
  let i8 ← row.level + 600#i64
  let high ← params.steps i8
  let i9 ← low + high
  let i10 ← 4096#u16 - 128#u16
  let i11 ← 2#u16 * i10
  let i12 ← i9 + i11
  let i13 ← i12 + 256#u16
  let i14 ← i13 / 512#u16
  let far ← i14 * 256#u16
  let half ← glaze.fixed.mul_shift b2 params.LN2_WIDE 100#u32
  let i15 ← 1#i128 <<< 83#i32
  let i16 ← lift (IScalar.cast .I128 b)
  let i17 ← 226#i128 * i16
  let i18 ← 1#i128 <<< 69#i32
  let i19 ← glaze.fixed.mul_div i17 i18 10000#i128
  let i20 ← i15 + i19
  let i21 ← 1#i128 <<< 91#i32
  let i22 ← 1#i128 <<< 109#i32
  let i23 ← params.LN2_WIDE >>> 17#i32
  let i24 ← 100000#i128 * i23
  let i25 ← glaze.fixed.mul_div i21 i22 i24
  let i26 ← i20 + i25
  let tolerance ← i26 >>> 20#i32
  let i27 ← row.t - 1#usize
  let i28 ← params.choose i27 row.f
  let sets ← lift (UScalar.cast .U64 i28)
  let e ← params.derive_loop sets 0#u32
  let i29 ← params.STEP_BITS + 1#u32
  let i30 ← i29 + e
  ok { row, b, low, high, far, half, tolerance, extra := i30 }

/-- [pingo::params::{pingo::params::Derived}::bits]:
    Source: 'glaze/shared/src/params.rs' -/
def _root_.pingo.params.Derived.bits
  (self : params.Derived) (m : Std.U8) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 m)
  i + self.extra

end pingo
