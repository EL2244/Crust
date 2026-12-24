-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Tables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::params::K]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.K : Std.Usize := 6#usize

/-- [rime_wider::params::L]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.L : Std.Usize := 5#usize

/-- [rime_wider::params::{rime_wider::params::Row}::g]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.g (self : params.Row) : Result Std.U16 := do
  let i ← self.n - self.t
  i + 1#u16

/-- [rime_wider::params::lcm]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.lcm (m : Std.U16) : Result Std.I64 := do
  let i ← lift (core.convert.num.FromUsizeU16.from m)
  Array.index_usize
    (Array.make 10#usize [
      1#i64, 1#i64, 2#i64, 6#i64, 12#i64, 60#i64, 60#i64, 420#i64, 840#i64,
      2520#i64
      ]) i

/-- [rime_wider::params::{rime_wider::params::Row}::lcm]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.lcm (self : params.Row) : Result Std.I64 := do
  let i ← params.Row.g self
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i self.t
  params.lcm i1

/-- [rime_wider::params::RESPONSE]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.params.RESPONSE : Result Std.Usize := 736#usize * params.L

/-- [rime_wider::params::TAU]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.TAU : Std.I128 := 49#i128

/-- [rime_wider::params::{rime_wider::params::Row}::padded_len]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.padded_len (self : params.Row) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let i1 ← 32#usize * i
  i1 * params.K

/-- [rime_wider::params::ANSWERS]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.ANSWERS : Std.Usize := 2#usize

/-- [rime_wider::params::KEM]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.KEM : Std.Usize := 1568#usize

/-- [rime_wider::keygen::IDENTITY]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.keygen.IDENTITY : Std.Usize := 2592#usize

/-- [rime_wider::params::{rime_wider::params::Row}::parties]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.parties (self : params.Row) : Result Std.Usize := do
  core.convert.IntoFrom.into core.convert.FromUsizeU16 self.n

/-- [rime_wider::params::{rime_wider::params::Row}::fraction_len]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.fraction_len (self : params.Row) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize self.grid)
  let i1 ← 32#usize * i
  let i2 ← params.L + params.K
  i1 * i2

/-- [rime_wider::params::{rime_wider::params::Row}::name]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.name (self : params.Row) : Result (Array Std.U8 5#usize) := do
  let matched : Bool ←
    match self.test with
    | params.Test.Matched _ _ _ _ => ok true
    | params.Test.Own _ _ _ _ _ => ok false
    | params.Test.None => ok false
  let i ← lift (UScalar.cast .U8 self.t)
  let i1 ← lift (UScalar.cast .U8 self.n)
  let i2 ← lift (core.convert.num.FromU8Bool.from (self.family != 0#usize))
  let i3 ← lift (core.convert.num.FromU8Bool.from matched)
  ok (Array.make 5#usize [ self.form, i, i1, i2, i3 ])

/-- [rime_wider::params::put]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.put
  (out : alloc.vec.Vec Std.U8) (v : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U64.to_le_bytes v)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [rime_wider::params::put_table]: loop body 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.put_table_loop.body
  (table : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize table a
    let out1 ← params.put out i
    ok (cont (iter1, out1))

/-- [rime_wider::params::put_table]: loop 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.put_table_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (table : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => params.put_table_loop.body table iter1 out1)
    (iter, out)

/-- [rime_wider::params::put_table]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.put_table
  (out : alloc.vec.Vec Std.U8) (table : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len table
  params.put_table_loop { start := 0#usize, «end» := i } out table

/-- [rime_wider::params::put_test]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.put_test
  (out : alloc.vec.Vec Std.U8) (test : params.Test) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match test with
  | params.Test.Matched bound «over» cells table =>
    let out1 ← params.put out 1#u64
    let out2 ← params.put out1 bound
    let out3 ← params.put out2 «over»
    let out4 ← params.put out3 cells
    let s := alloc.vec.Vec.deref table
    params.put_table out4 s
  | params.Test.Own ln_mz nom tilt off nb =>
    let out1 ← params.put out 2#u64
    let out2 ← params.put out1 ln_mz
    let out3 ← params.put out2 nom
    let i ← lift (IScalar.hcast .U64 tilt)
    let out4 ← params.put out3 i
    let i1 ← lift (IScalar.hcast .U64 off)
    let out5 ← params.put out4 i1
    let i2 ← lift (core.convert.num.FromU64U32.from nb)
    params.put out5 i2
  | params.Test.None => params.put out 3#u64

/-- [rime_wider::params::put_variances]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.put_variances
  (out : alloc.vec.Vec Std.U8) (v : Array (Std.U64 × Std.U64) 2#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (i, _) ← Array.index_usize v 0#usize
  let out1 ← params.put out i
  let (_, i1) ← Array.index_usize v 0#usize
  let out2 ← params.put out1 i1
  let (i2, _) ← Array.index_usize v 1#usize
  let out3 ← params.put out2 i2
  let (_, i3) ← Array.index_usize v 1#usize
  params.put out3 i3

/-- [rime_wider::params::put_sizes]: loop body 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.put_sizes_loop.body
  (sizes : Slice params.Size) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let s ← Slice.index_usize sizes a
    let i ← lift (core.convert.num.FromU64U16.from s.size)
    let out1 ← params.put out i
    let s1 ← Slice.index_usize sizes a
    let i1 ← lift (UScalar.cast .U64 s1.count)
    let out2 ← params.put out1 i1
    let s2 ← Slice.index_usize sizes a
    let out3 ← params.put_variances out2 s2.noise
    ok (cont (iter1, out3))

/-- [rime_wider::params::put_sizes]: loop 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.put_sizes_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (sizes : Slice params.Size) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => params.put_sizes_loop.body sizes iter1 out1)
    (iter, out)

/-- [rime_wider::params::put_sizes]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.put_sizes
  (out : alloc.vec.Vec Std.U8) (sizes : Slice params.Size) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len sizes
  params.put_sizes_loop { start := 0#usize, «end» := i } out sizes

/-- [rime_wider::params::put_estimates]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.put_estimates
  (out : alloc.vec.Vec Std.U8) (estimates : params.Estimates) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match estimates with
  | params.Estimates.Every size beta =>
    let out1 ← params.put out 1#u64
    let i ← lift (core.convert.num.FromU64U16.from size)
    let out2 ← params.put out1 i
    let i1 ← Array.index_usize beta 0#usize
    let i2 ← lift (IScalar.hcast .U64 i1)
    let out3 ← params.put out2 i2
    let i3 ← Array.index_usize beta 1#usize
    let i4 ← lift (IScalar.hcast .U64 i3)
    let out4 ← params.put out3 i4
    let i5 ← Array.index_usize beta 2#usize
    let i6 ← lift (IScalar.hcast .U64 i5)
    params.put out4 i6
  | params.Estimates.Family sizes fixed =>
    let out1 ← params.put out 2#u64
    let i ← lift (core.convert.num.FromU64U32.from fixed)
    let out2 ← params.put out1 i
    let s := alloc.vec.Vec.deref sizes
    params.put_sizes out2 s

/-- [rime_wider::params::{rime_wider::params::Row}::digest]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.digest
  (self : params.Row) : Result (Array Std.U8 64#usize) := do
  let a ← params.Row.name self
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (core.convert.num.FromU64U16.from self.f)
  let out1 ← params.put out i
  let i1 ← lift (UScalar.cast .U64 self.family)
  let out2 ← params.put out1 i1
  let i2 ← lift (core.convert.num.FromU64U32.from self.grid)
  let out3 ← params.put out2 i2
  let out4 ← params.put out3 self.variance
  let i3 ← lift (core.convert.num.FromU64U32.from self.bits)
  let out5 ← params.put out4 i3
  let out6 ← params.put out5 self.hidden
  let i4 ← lift (UScalar.cast .U64 self.attempts)
  let out7 ← params.put out6 i4
  let out8 ← params.put_variances out7 self.piece
  let out9 ← params.put_variances out8 self.noise
  let out10 ← params.put_estimates out9 self.estimates
  let out11 ← params.put_test out10 self.test
  let s1 := alloc.vec.Vec.deref out11
  labels.row s1

/-- [rime_wider::params::GRID]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.GRID : Std.U32 := 10#u32

/-- [rime_wider::params::own_groups]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.own_groups (r : Array Std.I64 18#usize) : Result params.Row := do
  let i ← Array.index_usize r 0#usize
  let i1 ← lift (IScalar.hcast .U16 i)
  let i2 ← Array.index_usize r 1#usize
  let i3 ← lift (IScalar.hcast .U16 i2)
  let i4 ← Array.index_usize r 0#usize
  let i5 ← lift (IScalar.hcast .U16 i4)
  let i6 ← i5 - 1#u16
  let i7 ← Array.index_usize r 6#usize
  let i8 ← lift (IScalar.hcast .U64 i7)
  let i9 ← Array.index_usize r 7#usize
  let i10 ← lift (IScalar.hcast .U64 i9)
  let i11 ← Array.index_usize r 8#usize
  let i12 ← lift (IScalar.hcast .U64 i11)
  let i13 ← Array.index_usize r 9#usize
  let i14 ← lift (IScalar.hcast .U64 i13)
  let i15 ← Array.index_usize r 2#usize
  let i16 ← lift (IScalar.hcast .U16 i15)
  let i17 ← Array.index_usize r 3#usize
  let i18 ← lift (IScalar.hcast .Usize i17)
  let i19 ← Array.index_usize r 8#usize
  let i20 ← lift (IScalar.hcast .U64 i19)
  let i21 ← Array.index_usize r 9#usize
  let i22 ← lift (IScalar.hcast .U64 i21)
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [
         {
           size := i16,
           count := i18,
           noise := (Array.make 2#usize [ (i20, 256#u64), (i22, 256#u64) ])
         }
         ] : Array params.Size 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i23 ← Array.index_usize r 13#usize
  let i24 ← lift (IScalar.hcast .U64 i23)
  let i25 ← Array.index_usize r 14#usize
  let i26 ← lift (IScalar.hcast .U64 i25)
  let i27 ← Array.index_usize r 15#usize
  let i28 ← Array.index_usize r 16#usize
  let i29 ← Array.index_usize r 17#usize
  let i30 ← lift (IScalar.hcast .U32 i29)
  let i31 ← Array.index_usize r 11#usize
  let i32 ← lift (IScalar.hcast .U64 i31)
  let i33 ← Array.index_usize r 12#usize
  let i34 ← lift (IScalar.hcast .U64 i33)
  let i35 ← Array.index_usize r 10#usize
  let i36 ← lift (IScalar.hcast .Usize i35)
  ok
    {
      form := 2#u8,
      t := i1,
      n := i3,
      f := i6,
      family := 0#usize,
      grid := 0#u32,
      piece := (Array.make 2#usize [ (i8, 256#u64), (i10, 256#u64) ]),
      noise := (Array.make 2#usize [ (i12, 256#u64), (i14, 256#u64) ]),
      estimates := (params.Estimates.Family ret 24#u32),
      test := (params.Test.Own i24 i26 i27 i28 i30),
      variance := i32,
      bits := 10#u32,
      hidden := i34,
      attempts := i36,
      proved := true
    }

/-- [rime_wider::params::OWN_GROUPS]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.params.OWN_GROUPS : Array (Array Std.I64 18#usize) 4#usize :=
  Array.make 4#usize [
    Array.make 18#usize [
      3#i64, 10#i64, 5#i64, 0#i64, 0#i64, 1#i64, 153945#i64, 6461#i64,
      813290#i64, 34133#i64, 11#i64, 159400000#i64, 22248#i64,
      195300000000#i64, 568700000#i64, 32#i64, (-37083821376)#i64, 9#i64
      ],
    Array.make 18#usize [
      3#i64, 25#i64, 12#i64, 1725#i64, 0#i64, 1#i64, 61047#i64, 2563#i64,
      8512635#i64, 357259#i64, 16#i64, 163100000#i64, 22496#i64,
      241400000000#i64, 827400000#i64, 32#i64, (-37754910016)#i64, 10#i64
      ],
    Array.make 18#usize [
      3#i64, 64#i64, 32#i64, 3906#i64, 0#i64, 1#i64, 50165#i64, 2106#i64,
      19109439#i64, 801987#i64, 19#i64, 165000000#i64, 22622#i64,
      269500000000#i64, 964000000#i64, 28#i64, (-34337189790)#i64, 10#i64
      ],
    Array.make 18#usize [
      5#i64, 25#i64, 9#i64, 29516#i64, 0#i64, 1#i64, 61047#i64, 2563#i64,
      76444140#i64, 3208214#i64, 210#i64, 109600000#i64, 23999#i64,
      21830000000000#i64, 90270000000#i64, 26#i64, (-30607010694)#i64, 13#i64
      ]
    ]

/-- [rime_wider::params::table]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.table
  (t : Std.I64) : Result ((alloc.vec.Vec Std.U64) × Std.U64) := do
  match t with
  | 0#iscalar =>
    let s ← lift (Array.to_slice tables.FOUR_7_10)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    ok (v, 20#u64)
  | 1#iscalar =>
    let s ← lift (Array.to_slice tables.RAMP_9_13)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    ok (v, 10#u64)
  | 2#iscalar =>
    let s ← lift (Array.to_slice tables.RAMP_13_19)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    ok (v, 10#u64)
  | 3#iscalar =>
    let s ← lift (Array.to_slice tables.RAMP_17_25)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    ok (v, 10#u64)
  | _ =>
    let s ← lift (Array.to_slice tables.WIDE_17_25)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    ok (v, 10#u64)

/-- [rime_wider::params::ramp]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.ramp (r : Array Std.I64 21#usize) : Result params.Row := do
  let i ← Array.index_usize r 18#usize
  let (table, cells) ← params.table i
  let i1 ← Array.index_usize r 0#usize
  let i2 ← lift (IScalar.hcast .U16 i1)
  let i3 ← Array.index_usize r 1#usize
  let i4 ← lift (IScalar.hcast .U16 i3)
  let i5 ← Array.index_usize r 2#usize
  let i6 ← lift (IScalar.hcast .U16 i5)
  let i7 ← Array.index_usize r 3#usize
  let i8 ← lift (IScalar.hcast .Usize i7)
  let i9 ← Array.index_usize r 5#usize
  let i10 ← lift (IScalar.hcast .U64 i9)
  let i11 ← Array.index_usize r 6#usize
  let i12 ← lift (IScalar.hcast .U64 i11)
  let i13 ← Array.index_usize r 7#usize
  let i14 ← lift (IScalar.hcast .U64 i13)
  let i15 ← Array.index_usize r 8#usize
  let i16 ← lift (IScalar.hcast .U64 i15)
  let i17 ← Array.index_usize r 4#usize
  let i18 ← lift (IScalar.hcast .U16 i17)
  let i19 ← Array.index_usize r 9#usize
  let i20 ← Array.index_usize r 10#usize
  let i21 ← Array.index_usize r 11#usize
  let i22 ← Array.index_usize r 13#usize
  let i23 ← lift (IScalar.hcast .U64 i22)
  let i24 ← Array.index_usize r 14#usize
  let i25 ← lift (IScalar.hcast .U64 i24)
  let i26 ← Array.index_usize r 12#usize
  let i27 ← lift (IScalar.hcast .U64 i26)
  let i28 ← Array.index_usize r 15#usize
  let i29 ← lift (IScalar.hcast .U32 i28)
  let i30 ← Array.index_usize r 16#usize
  let i31 ← lift (IScalar.hcast .U64 i30)
  let i32 ← Array.index_usize r 17#usize
  let i33 ← lift (IScalar.hcast .Usize i32)
  let i34 ← Array.index_usize r 19#usize
  ok
    {
      form := 1#u8,
      t := i2,
      n := i4,
      f := i6,
      family := i8,
      grid := params.GRID,
      piece := (Array.make 2#usize [ (i10, 1#u64), (i12, 1#u64) ]),
      noise := (Array.make 2#usize [ (i14, 1#u64), (i16, 1#u64) ]),
      estimates :=
        (params.Estimates.Every i18 (Array.make 3#usize [ i19, i20, i21 ])),
      test := (params.Test.Matched i23 i25 cells table),
      variance := i27,
      bits := i29,
      hidden := i31,
      attempts := i33,
      proved := (i34 = 1#i64)
    }

/-- [rime_wider::params::RAMP]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.params.RAMP : Array (Array Std.I64 21#usize) 5#usize :=
  Array.make 5#usize [
    Array.make 21#usize [
      7#i64, 10#i64, 3#i64, 0#i64, 3#i64, 8738330#i64, 347056#i64,
      28620558#i64, 1136706#i64, 231694#i64, 112516#i64, 77813#i64,
      66500000#i64, 207#i64, 5000#i64, 10#i64, 22465#i64, 6#i64, 0#i64, 1#i64,
      0#i64
      ],
    Array.make 21#usize [
      9#i64, 13#i64, 4#i64, 0#i64, 3#i64, 3324659#i64, 132044#i64,
      70630292#i64, 2805182#i64, 102376#i64, 48276#i64, 33214#i64,
      55500000#i64, 83#i64, 2000#i64, 10#i64, 23449#i64, 9#i64, 1#i64, 1#i64,
      0#i64
      ],
    Array.make 21#usize [
      13#i64, 19#i64, 6#i64, 0#i64, 3#i64, 359523#i64, 14279#i64,
      243070389#i64, 9653884#i64, 33003#i64, 14348#i64, 9865#i64, 41600000#i64,
      419#i64, 10000#i64, 11#i64, 23643#i64, 20#i64, 2#i64, 1#i64, 0#i64
      ],
    Array.make 21#usize [
      17#i64, 25#i64, 8#i64, 0#i64, 3#i64, 29849#i64, 1186#i64, 580856828#i64,
      23069550#i64, 14840#i64, 5904#i64, 4184#i64, 33200000#i64, 427#i64,
      10000#i64, 11#i64, 24253#i64, 50#i64, 3#i64, 1#i64, 0#i64
      ],
    Array.make 21#usize [
      17#i64, 25#i64, 8#i64, 30000#i64, 2#i64, 968439#i64, 38463#i64,
      627030159#i64, 24903389#i64, 36602#i64, 13118#i64, 0#i64, 34500000#i64,
      49#i64, 1000#i64, 11#i64, 24704#i64, 103#i64, 4#i64, 1#i64, 0#i64
      ]
    ]

/-- [rime_wider::params::rows]: loop body 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.rows_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    params.Row)) (alloc.vec.Vec params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ← Array.index_usize params.RAMP a
    let r ← params.ramp a1
    let out1 ← alloc.vec.Vec.push out r
    ok (cont (iter1, out1))

/-- [rime_wider::params::rows]: loop 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.rows_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec params.Row) :
  Result (alloc.vec.Vec params.Row)
  := do
  loop
    (fun (iter1, out1) => params.rows_loop0.body iter1 out1)
    (iter, out)

/-- [rime_wider::params::rows]: loop body 1:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.rows_loop1.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    params.Row)) (alloc.vec.Vec params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ← Array.index_usize params.OWN_GROUPS a
    let r ← params.own_groups a1
    let out1 ← alloc.vec.Vec.push out r
    ok (cont (iter1, out1))

/-- [rime_wider::params::rows]: loop 1:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.rows_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec params.Row) :
  Result (alloc.vec.Vec params.Row)
  := do
  loop
    (fun (iter1, out1) => params.rows_loop1.body iter1 out1)
    (iter, out)

/-- [rime_wider::params::rows]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.rows : Result (alloc.vec.Vec params.Row) := do
  let s ← lift (Array.to_slice params.RAMP)
  let i := Slice.len s
  let out ←
    params.rows_loop0 { start := 0#usize, «end» := i } (alloc.vec.Vec.new
      params.Row)
  let s1 ← lift (Array.to_slice params.OWN_GROUPS)
  let i1 := Slice.len s1
  params.rows_loop1 { start := 0#usize, «end» := i1 } out

/-- [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Size}::clone]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Size.Insts.CoreCloneClone.clone
  (self : params.Size) : Result params.Size := do
  let i ← lift (core.clone.impls.CloneU16.clone self.size)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.count)
  let a ←
    core.array.CloneArray.clone (BuiltinClone (Std.U64 × Std.U64)) self.noise
  ok { size := i, count := i1, noise := a }

/-- Trait implementation: [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Size}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Size.Insts.CoreCloneClone : core.clone.Clone params.Size := {
  clone := params.Size.Insts.CoreCloneClone.clone
}

/-- [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Estimates}::clone]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Estimates.Insts.CoreCloneClone.clone
  (self : params.Estimates) : Result params.Estimates := do
  match self with
  | params.Estimates.Every __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneU16.clone __self_0)
    let a ← core.array.CloneArray.clone core.clone.CloneI64 __self_1
    ok (params.Estimates.Every i a)
  | params.Estimates.Family __self_0 __self_1 =>
    let v ← alloc.vec.CloneVec.clone params.Size.Insts.CoreCloneClone __self_0
    let i ← lift (core.clone.impls.CloneU32.clone __self_1)
    ok (params.Estimates.Family v i)

/-- [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Test}::clone]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Test.Insts.CoreCloneClone.clone
  (self : params.Test) : Result params.Test := do
  match self with
  | params.Test.Matched __self_0 __self_1 __self_2 __self_3 =>
    let i ← lift (core.clone.impls.CloneU64.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU64.clone __self_1)
    let i2 ← lift (core.clone.impls.CloneU64.clone __self_2)
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 __self_3
    ok (params.Test.Matched i i1 i2 v)
  | params.Test.Own __self_0 __self_1 __self_2 __self_3 __self_4 =>
    let i ← lift (core.clone.impls.CloneU64.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU64.clone __self_1)
    let i2 ← lift (core.clone.impls.CloneI64.clone __self_2)
    let i3 ← lift (core.clone.impls.CloneI64.clone __self_3)
    let i4 ← lift (core.clone.impls.CloneU32.clone __self_4)
    ok (params.Test.Own i i1 i2 i3 i4)
  | params.Test.None => ok params.Test.None

/-- [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Row}::clone]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.Insts.CoreCloneClone.clone
  (self : params.Row) : Result params.Row := do
  let i ← lift (core.clone.impls.CloneU8.clone self.form)
  let i1 ← lift (core.clone.impls.CloneU16.clone self.t)
  let i2 ← lift (core.clone.impls.CloneU16.clone self.n)
  let i3 ← lift (core.clone.impls.CloneU16.clone self.f)
  let i4 ← lift (core.clone.impls.CloneUsize.clone self.family)
  let i5 ← lift (core.clone.impls.CloneU32.clone self.grid)
  let a ←
    core.array.CloneArray.clone (BuiltinClone (Std.U64 × Std.U64)) self.piece
  let a1 ←
    core.array.CloneArray.clone (BuiltinClone (Std.U64 × Std.U64)) self.noise
  let e ← params.Estimates.Insts.CoreCloneClone.clone self.estimates
  let t ← params.Test.Insts.CoreCloneClone.clone self.test
  let i6 ← lift (core.clone.impls.CloneU64.clone self.variance)
  let i7 ← lift (core.clone.impls.CloneU32.clone self.bits)
  let i8 ← lift (core.clone.impls.CloneU64.clone self.hidden)
  let i9 ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let b ← lift (core.clone.impls.CloneBool.clone self.proved)
  ok
    {
      form := i,
      t := i1,
      n := i2,
      f := i3,
      family := i4,
      grid := i5,
      piece := a,
      noise := a1,
      estimates := e,
      test := t,
      variance := i6,
      bits := i7,
      hidden := i8,
      attempts := i9,
      proved := b
    }

/-- [rime_wider::params::{rime_wider::params::Row}::named]: loop body 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.Row.named_loop.body
  (b : Slice Std.U8) (all : alloc.vec.Vec params.Row)
  (iter : core.ops.range.Range Std.Usize) (found : Option params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option params.Row))
    (Option params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Row)
        all a
    let a1 ← params.Row.name r
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := 5#usize }
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    if b1
    then
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Row)
          all a
      let r2 ← params.Row.Insts.CoreCloneClone.clone r1
      ok (cont (iter1, some r2))
    else ok (cont (iter1, found))

/-- [rime_wider::params::{rime_wider::params::Row}::named]: loop 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.Row.named_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (all : alloc.vec.Vec params.Row) (found : Option params.Row) :
  Result (Option params.Row)
  := do
  loop
    (fun (iter1, found1) => params.Row.named_loop.body b all iter1 found1)
    (iter, found)

/-- [rime_wider::params::{rime_wider::params::Row}::named]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.named (b : Slice Std.U8) : Result (Option params.Row) := do
  let i := Slice.len b
  if i < 5#usize
  then ok none
  else
    let all ← params.rows
    let i1 := alloc.vec.Vec.len all
    params.Row.named_loop { start := 0#usize, «end» := i1 } b all none

/-- [rime_wider::params::RESERVE]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.RESERVE : Std.U64 := 2798978#u64

/-- [rime_wider::params::FILTER]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.FILTER : Std.I128 := 1250#i128

/-- [rime_wider::params::WEIGHT]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.WEIGHT : Std.U32 := 20#u32

/-- [rime_wider::params::noise_in]: loop body 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.noise_in_loop.body
  (sizes : Slice params.Size) (members : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (found : Option (Array (Std.U64 × Std.U64) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Array
    (Std.U64 × Std.U64) 2#usize))) (Option (Array (Std.U64 × Std.U64)
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let b := core.option.Option.is_none found
    if b
    then
      let s ← Slice.index_usize sizes a
      if s.size = members
      then let s1 ← Slice.index_usize sizes a
           ok (cont (iter1, some s1.noise))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [rime_wider::params::noise_in]: loop 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.noise_in_loop
  (iter : core.ops.range.Range Std.Usize) (sizes : Slice params.Size)
  (members : Std.U16) (found : Option (Array (Std.U64 × Std.U64) 2#usize)) :
  Result (Option (Array (Std.U64 × Std.U64) 2#usize))
  := do
  loop
    (fun (iter1, found1) => params.noise_in_loop.body sizes members iter1
      found1)
    (iter, found)

/-- [rime_wider::params::noise_in]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.noise_in
  (sizes : Slice params.Size) (members : Std.U16) :
  Result (Option (Array (Std.U64 × Std.U64) 2#usize))
  := do
  let i := Slice.len sizes
  params.noise_in_loop { start := 0#usize, «end» := i } sizes members none

/-- [rime_wider::params::{rime_wider::params::Estimates}::noise_of]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Estimates.noise_of
  (self : params.Estimates) (members : Std.U16) :
  Result (Option (Array (Std.U64 × Std.U64) 2#usize))
  := do
  match self with
  | params.Estimates.Every _ _ => ok none
  | params.Estimates.Family sizes _ =>
    let s := alloc.vec.Vec.deref sizes
    params.noise_in s members

/-- [rime_wider::params::{rime_wider::params::Row}::signers]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.signers (self : params.Row) : Result Std.Usize := do
  core.convert.IntoFrom.into core.convert.FromUsizeU16 self.t

/-- [rime_wider::params::HASH]
    Source: 'rime-wider/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.params.HASH : Std.Usize := 48#usize

/-- Trait implementation: [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Test}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Test.Insts.CoreCloneClone : core.clone.Clone params.Test := {
  clone := params.Test.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Estimates}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Estimates.Insts.CoreCloneClone : core.clone.Clone params.Estimates
  := {
  clone := params.Estimates.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Row}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Row.Insts.CoreCloneClone : core.clone.Clone params.Row := {
  clone := params.Row.Insts.CoreCloneClone.clone
}

/-- [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Cover}::clone]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Cover.Insts.CoreCloneClone.clone
  (self : params.Cover) : Result params.Cover := do
  ok self

/-- Trait implementation: [rime_wider::params::{impl core::clone::Clone for rime_wider::params::Cover}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Cover.Insts.CoreCloneClone : core.clone.Clone params.Cover := {
  clone := params.Cover.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_wider::params::{impl core::marker::Copy for rime_wider::params::Cover}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Cover.Insts.CoreMarkerCopy : core.marker.Copy params.Cover := {
  cloneInst := params.Cover.Insts.CoreCloneClone
}

/-- Trait implementation: [rime_wider::params::{impl core::marker::StructuralPartialEq for rime_wider::params::Cover}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Cover.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Cover := {
}

/-- [rime_wider::params::{impl core::cmp::PartialEq<rime_wider::params::Cover> for rime_wider::params::Cover}::eq]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Cover.Insts.CoreCmpPartialEqCover.eq
  (self : params.Cover) (other : params.Cover) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [rime_wider::params::{impl core::cmp::PartialEq<rime_wider::params::Cover> for rime_wider::params::Cover}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
impl_def params.Cover.Insts.CoreCmpPartialEqCover : core.cmp.PartialEq
  params.Cover params.Cover := {
  eq := params.Cover.Insts.CoreCmpPartialEqCover.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Cover.Insts.CoreCmpPartialEqCover
}

/-- [rime_wider::params::{impl core::cmp::Eq for rime_wider::params::Cover}::assert_fields_are_eq]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Cover.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Cover) : Result Unit := do
  ok ()

/-- Trait implementation: [rime_wider::params::{impl core::cmp::Eq for rime_wider::params::Cover}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Cover.Insts.CoreCmpEq : core.cmp.Eq params.Cover := {
  partialEqInst := params.Cover.Insts.CoreCmpPartialEqCover
  assert_fields_are_eq := params.Cover.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime_wider::params::{impl core::fmt::Debug for rime_wider::params::Cover}::fmt]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Cover.Insts.CoreFmtDebug.fmt
  (self : params.Cover) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | params.Cover.Theorem => core.fmt.Formatter.write_str f (Rust.toStr "Theorem")
  | params.Cover.Groups => core.fmt.Formatter.write_str f (Rust.toStr "Groups")
  | params.Cover.Outside => core.fmt.Formatter.write_str f (Rust.toStr "Outside")

/-- Trait implementation: [rime_wider::params::{impl core::fmt::Debug for rime_wider::params::Cover}]
    Source: 'rime-wider/src/params.rs' -/
@[reducible]
def _root_.rime_wider.params.Cover.Insts.CoreFmtDebug : core.fmt.Debug params.Cover := {
  fmt := params.Cover.Insts.CoreFmtDebug.fmt
}

/-- [rime_wider::params::fits]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.fits (v : Array Std.U64 2#usize) : Result Bool := do
  let i ← Array.index_usize v 0#usize
  if i >= 64#u64
  then
    let i1 ← Array.index_usize v 1#usize
    if i1 >= 64#u64
    then
      let i2 ← Array.index_usize v 0#usize
      let i3 ← 256#u64 * 496#u64
      let i4 ← 1#u64 <<< 24#i32
      let i5 ← i3 * i4
      if i2 <= i5
      then
        let i6 ← Array.index_usize v 1#usize
        let i7 ← 256#u64 * 496#u64
        let i8 ← 1#u64 <<< 20#i32
        let i9 ← i7 * i8
        ok (i6 <= i9)
      else ok false
    else ok false
  else ok false

/-- [rime_wider::params::sizes_of]: loop body 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.sizes_of_loop.body
  (n : Std.U16) (sizes : Slice (Std.U16 × Std.Usize × (Array Std.U64 2#usize)))
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec params.Size)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    params.Size) × Bool) ((alloc.vec.Vec params.Size) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (list, fine))
  | some a =>
    let (size, _, _) ← Slice.index_usize sizes a
    let (_, count, _) ← Slice.index_usize sizes a
    let (_, _, noise) ← Slice.index_usize sizes a
    let (iter2, b) ←
      if size != 0#u16
      then
        if size <= n
        then
          do
          let b1 ← params.fits noise
          let b2 : Bool ←
            if b1
            then
              do
              let s := alloc.vec.Vec.deref list
              let o1 ← params.noise_in s size
              ok (core.option.Option.is_none o1)
            else ok false
          ok (iter1, b2)
        else ok (iter1, false)
      else ok (iter1, false)
    let i ← Array.index_usize noise 0#usize
    let i1 ← Array.index_usize noise 1#usize
    let list1 ←
      alloc.vec.Vec.push list
        ({
           size,
           count,
           noise := (Array.make 2#usize [ (i, 256#u64), (i1, 256#u64) ])
         } : params.Size)
    ok (cont (iter2, list1, fine && b))

/-- [rime_wider::params::sizes_of]: loop 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.sizes_of_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.U16)
  (sizes : Slice (Std.U16 × Std.Usize × (Array Std.U64 2#usize)))
  (list : alloc.vec.Vec params.Size) (fine : Bool) :
  Result ((alloc.vec.Vec params.Size) × Bool)
  := do
  loop
    (fun (iter1, list1, fine1) => params.sizes_of_loop.body n sizes iter1 list1
      fine1)
    (iter, list, fine)

/-- [rime_wider::params::sizes_of]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.sizes_of
  (n : Std.U16) (sizes : Slice (Std.U16 × Std.Usize × (Array Std.U64 2#usize)))
  :
  Result ((alloc.vec.Vec params.Size) × Bool)
  := do
  let i := Slice.len sizes
  params.sizes_of_loop { start := 0#usize, «end» := i } n sizes
    (alloc.vec.Vec.new params.Size) true

/-- [rime_wider::params::{rime_wider::params::Row}::groups]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.groups
  (t : Std.U16) (n : Std.U16) (piece1 : Array Std.U64 2#usize)
  (sizes : Slice (Std.U16 × Std.Usize × (Array Std.U64 2#usize))) :
  Result (Option params.Row)
  := do
  let (list, fine) ← params.sizes_of n sizes
  if fine
  then
    if t < 2#u16
    then ok none
    else
      if t >= n
      then ok none
      else
        if n > 63#u16
        then ok none
        else
          let b ← params.fits piece1
          if b
          then
            let b1 ← alloc.vec.Vec.is_empty Global list
            if b1
            then ok none
            else
              let i ← n - t
              let i1 ← i + 1#u16
              let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i1 t
              if i2 > 9#u16
              then ok none
              else
                let i3 ← t - 1#u16
                let i4 ← Array.index_usize piece1 0#usize
                let i5 ← Array.index_usize piece1 1#usize
                let i6 ← 1#u64 <<< 20#i32
                let i7 ← 1#u64 <<< 14#i32
                ok (some
                  {
                    form := 3#u8,
                    t,
                    n,
                    f := i3,
                    family := 0#usize,
                    grid := 0#u32,
                    piece :=
                      (Array.make 2#usize [ (i4, 256#u64), (i5, 256#u64) ]),
                    noise :=
                      (Array.make 2#usize [ (1#u64, 1#u64), (1#u64, 1#u64) ]),
                    estimates := (params.Estimates.Family list 24#u32),
                    test := params.Test.None,
                    variance := i6,
                    bits := 10#u32,
                    hidden := i7,
                    attempts := 1#usize,
                    proved := false
                  })
          else ok none
  else ok none

/-- [rime_wider::params::{rime_wider::params::Row}::find_form]: loop body 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop_body]
def _root_.rime_wider.params.Row.find_form_loop.body
  (form : Std.U8) (t : Std.U16) (n : Std.U16) (family1 : Std.Usize)
  (matched : Bool) (all : alloc.vec.Vec params.Row)
  (iter : core.ops.range.Range Std.Usize) (found : Option params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option params.Row))
    (Option params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Row)
        all a
    let (t1, kind) ←
      match r.test with
      | params.Test.Matched _ _ _ _ => ok (r.test, true)
      | params.Test.Own _ _ _ _ _ => ok (r.test, false)
      | params.Test.None => ok (params.Test.None, false)
    if r.form = form
    then
      if r.t = t
      then
        if r.n = n
        then
          if r.family = family1
          then
            if form = 2#u8
            then
              let r1 ←
                params.Row.Insts.CoreCloneClone.clone { r with test := t1 }
              ok (cont (iter1, some r1))
            else
              if kind = matched
              then
                let r1 ←
                  params.Row.Insts.CoreCloneClone.clone { r with test := t1 }
                ok (cont (iter1, some r1))
              else ok (cont (iter1, found))
          else ok (cont (iter1, found))
        else ok (cont (iter1, found))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [rime_wider::params::{rime_wider::params::Row}::find_form]: loop 0:
    Source: 'rime-wider/src/params.rs' -/
@[rust_loop]
def _root_.rime_wider.params.Row.find_form_loop
  (iter : core.ops.range.Range Std.Usize) (form : Std.U8) (t : Std.U16)
  (n : Std.U16) (family1 : Std.Usize) (matched : Bool)
  (found : Option params.Row) (all : alloc.vec.Vec params.Row) :
  Result (Option params.Row)
  := do
  loop
    (fun (iter1, found1) => params.Row.find_form_loop.body form t n family1
      matched all iter1 found1)
    (iter, found)

/-- [rime_wider::params::{rime_wider::params::Row}::find_form]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.find_form
  (form : Std.U8) (t : Std.U16) (n : Std.U16) (family1 : Std.Usize)
  (matched : Bool) :
  Result (Option params.Row)
  := do
  let all ← params.rows
  let i := alloc.vec.Vec.len all
  params.Row.find_form_loop { start := 0#usize, «end» := i } form t n family1
    matched none all

/-- [rime_wider::params::{rime_wider::params::Row}::find]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.find
  (t : Std.U16) (n : Std.U16) (family1 : Std.Usize) :
  Result (Option params.Row)
  := do
  params.Row.find_form 1#u8 t n family1 true

/-- [rime_wider::params::{rime_wider::params::Row}::corrupt]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.corrupt (self : params.Row) : Result Std.Usize := do
  core.convert.IntoFrom.into core.convert.FromUsizeU16 self.f

/-- [rime_wider::params::{rime_wider::params::Row}::attempts]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.impl.attempts (self : params.Row) : Result Std.Usize := do
  ok self.attempts

/-- [rime_wider::params::{rime_wider::params::Row}::family]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.impl.family (self : params.Row) : Result Std.Usize := do
  ok self.family

/-- [rime_wider::params::{rime_wider::params::Row}::cover]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.cover (self : params.Row) : Result params.Cover := do
  if self.proved
  then
    match self.form with
    | 1#uscalar =>
      match self.test with
      | params.Test.Matched _ _ _ _ => ok params.Cover.Theorem
      | params.Test.Own _ _ _ _ _ => ok params.Cover.Groups
      | params.Test.None => ok params.Cover.Groups
    | _ => ok params.Cover.Groups
  else ok params.Cover.Outside

/-- [rime_wider::params::{rime_wider::params::Row}::tested]:
    Source: 'rime-wider/src/params.rs' -/
def _root_.rime_wider.params.Row.tested (self : params.Row) : Result Bool := do
  let b : Bool ←
    match self.test with
    | params.Test.Matched _ _ _ _ => ok false
    | params.Test.Own _ _ _ _ _ => ok false
    | params.Test.None => ok true
  ok (¬ b)

end rime_wider
