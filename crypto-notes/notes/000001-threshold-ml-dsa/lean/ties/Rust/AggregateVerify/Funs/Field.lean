-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Clmul
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Clmul
import Rust.AggregateVerify.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::field::{impl core::clone::Clone for aggregate_verify::field::E<D>}::clone]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.Insts.CoreCloneClone.clone
  {D : Std.Usize} (self : field.E D) : Result (field.E D) := do
  ok self

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::ZERO]
    Source: 'aggregate/verify/src/field.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.field.E.ZERO (D : Std.Usize) : Result (field.E D) := do
  if D = 3#usize
  then ok ()
  else massert (D = 4#usize)
  let a := Array.repeat D 0#u64
  ok a

/-- [aggregate_verify::field::{impl core::cmp::PartialEq<aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::eq]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.Insts.CoreCmpPartialEqE.eq
  {D : Std.Usize} (self : field.E D) (other : field.E D) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::is_zero]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.is_zero {D : Std.Usize} (self : field.E D) : Result Bool := do
  let e ← field.E.ZERO D
  field.E.Insts.CoreCmpPartialEqE.eq self e

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::from_words]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.from_words
  (D : Std.Usize) (a : Std.U64) (b : Std.U64) (c : Std.U64) (d : Std.U64) :
  Result (field.E D)
  := do
  let r := Array.repeat D 0#u64
  let r1 ← Array.update r 0#usize a
  let r2 ← Array.update r1 1#usize b
  let (_, index_mut_back) ← Array.index_mut_usize r2 2#usize
  if D = 4#usize
  then
    let i ← D - 1#usize
    let r3 := index_mut_back c
    let r4 ← Array.update r3 i d
    ok r4
  else let r3 := index_mut_back c
       ok r3

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::reduce_low]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.reduce_low
  {D : Std.Usize} (HW : Bool) (self : field.Wide D) : Result (field.E D) := do
  let v ← Array.index_usize self.c 0#usize
  let v1 ← Array.index_usize self.c 1#usize
  let v2 ← clmul.V.reduce v v1
  let a ← clmul.imp.V.get v2
  let a1 ← Array.index_usize a 0#usize
  let b ← Array.index_usize a 1#usize
  let v3 ←
    if D = 3#usize
    then do
         let v4 ← Array.index_usize self.c 2#usize
         clmul.V.reduce_one HW v4
    else
      do
      let v4 ← Array.index_usize self.c 2#usize
      let v5 ← Array.index_usize self.c 3#usize
      clmul.V.reduce v4 v5
  let a2 ← clmul.imp.V.get v3
  let c ← Array.index_usize a2 0#usize
  let d ← Array.index_usize a2 1#usize
  field.E.from_words D a1 b c d

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::reduce_with]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.reduce_with
  {D : Std.Usize} (HW : Bool) (self : field.Wide D) : Result (field.E D) := do
  if D = 3#usize
  then field.Wide.reduce_low HW self
  else
    let v ← Array.index_usize self.c 5#usize
    let v1 ← Array.index_usize self.c 6#usize
    let c5 ← clmul.imp.V.xor v v1
    let v2 ← Array.index_usize self.c 4#usize
    let c4 ← clmul.imp.V.xor v2 c5
    let v3 ← Array.index_usize self.c 0#usize
    let v4 ← clmul.imp.V.xor v3 c4
    let v5 ← Array.index_usize self.c 1#usize
    let v6 ← Array.index_usize self.c 4#usize
    let v7 ← clmul.imp.V.xor v5 v6
    let v8 ← clmul.V.times_x c4
    let v9 ← clmul.imp.V.xor v7 v8
    let lo ← clmul.V.reduce v4 v9
    let v10 ← Array.index_usize self.c 2#usize
    let v11 ← Array.index_usize self.c 5#usize
    let v12 ← clmul.imp.V.xor v10 v11
    let v13 ← clmul.V.times_x c5
    let c2 ← clmul.imp.V.xor v12 v13
    let v14 ← Array.index_usize self.c 3#usize
    let v15 ← Array.index_usize self.c 4#usize
    let v16 ← clmul.imp.V.xor v14 v15
    let v17 ← Array.index_usize self.c 5#usize
    let v18 ← clmul.imp.V.xor v16 v17
    let v19 ← Array.index_usize self.c 6#usize
    let v20 ← clmul.V.times_x v19
    let c3 ← clmul.imp.V.xor v18 v20
    let hi ←
      if HW
      then
        do
        let v21 ← clmul.V.reduce_one HW c2
        let v22 ← clmul.V.reduce_one HW c3
        clmul.imp.V.los v21 v22
      else clmul.V.reduce c2 c3
    let a ← clmul.imp.V.get lo
    let a1 ← clmul.imp.V.get hi
    let a2 ← Array.index_usize a 0#usize
    let b ← Array.index_usize a 1#usize
    let c ← Array.index_usize a1 0#usize
    let d ← Array.index_usize a1 1#usize
    field.E.from_words D a2 b c d

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::reduce]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.reduce
  {D : Std.Usize} (self : field.Wide D) : Result (field.E D) := do
  let b ← clmul.hw
  if b
  then field.Wide.reduce_with true self
  else field.Wide.reduce_with false self

/-- [aggregate_verify::field::kara]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.kara
  (HW : Bool) (a : clmul.imp.V) (b : clmul.imp.V) :
  Result (Array clmul.imp.V 3#usize)
  := do
  let lo ← clmul.V.mul HW 0#u8 a b
  let hi ← clmul.V.mul HW 17#u8 a b
  if HW
  then
    let v ← clmul.V.mul HW 1#u8 a b
    let v1 ← clmul.V.mul HW 16#u8 a b
    let mid ← clmul.imp.V.xor v v1
    ok (Array.make 3#usize [ lo, mid, hi ])
  else
    let v ← clmul.imp.V.his a a
    let v1 ← clmul.imp.V.xor a v
    let v2 ← clmul.imp.V.his b b
    let v3 ← clmul.imp.V.xor b v2
    let v4 ← clmul.V.mul HW 0#u8 v1 v3
    let v5 ← clmul.imp.V.xor v4 lo
    let mid ← clmul.imp.V.xor v5 hi
    ok (Array.make 3#usize [ lo, mid, hi ])

/-- [aggregate_verify::field::halves]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.halves
  {D : Std.Usize} (a : field.E D) : Result (clmul.imp.V × clmul.imp.V) := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize a 1#usize
  let v ← clmul.imp.V.new i i1
  let i2 ← Array.index_usize a 2#usize
  let i3 ←
    if D = 4#usize
    then do
         let i4 ← D - 1#usize
         Array.index_usize a i4
    else ok 0#u64
  let v1 ← clmul.imp.V.new i2 i3
  ok (v, v1)

/-- [aggregate_verify::field::wide]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.wide
  (HW : Bool) {D : Std.Usize} (a : field.E D) (b : field.E D) :
  Result (field.Wide D)
  := do
  let p ← field.halves a
  let p1 ← field.halves b
  let z ← clmul.V.zero
  let (a0, a1) := p
  let (b0, b1) := p1
  if D = 3#usize
  then
    let p0 ← clmul.V.mul HW 0#u8 a0 b0
    let p11 ← clmul.V.mul HW 17#u8 a0 b0
    let p2 ← clmul.V.mul HW 0#u8 a1 b1
    let v ← clmul.imp.V.los a1 a1
    let s ← clmul.imp.V.xor a0 v
    let v1 ← clmul.imp.V.los b1 b1
    let t ← clmul.imp.V.xor b0 v1
    let p02 ← clmul.V.mul HW 0#u8 s t
    let p12 ← clmul.V.mul HW 17#u8 s t
    let v2 ← clmul.imp.V.his s s
    let v3 ← clmul.imp.V.xor s v2
    let v4 ← clmul.imp.V.his t t
    let v5 ← clmul.imp.V.xor t v4
    let p01 ← clmul.V.mul HW 0#u8 v3 v5
    let q ← clmul.imp.V.xor p0 p11
    let v6 ← clmul.imp.V.xor q p2
    let v7 ← clmul.imp.V.xor v6 p12
    let v8 ← clmul.imp.V.xor p0 p01
    let v9 ← clmul.imp.V.xor v8 p12
    let v10 ← clmul.imp.V.xor q p02
    ok { c := (Array.make 7#usize [ v7, v9, v10, z, z, z, z ]) }
  else
    let l ← field.kara HW a0 b0
    let h ← field.kara HW a1 b1
    let v ← clmul.imp.V.xor a0 a1
    let v1 ← clmul.imp.V.xor b0 b1
    let m ← field.kara HW v v1
    let v2 ← Array.index_usize l 2#usize
    let v3 ← Array.index_usize h 0#usize
    let t ← clmul.imp.V.xor v2 v3
    let v4 ← Array.index_usize l 0#usize
    let v5 ← Array.index_usize l 1#usize
    let v6 ← Array.index_usize m 0#usize
    let v7 ← Array.index_usize l 0#usize
    let v8 ← clmul.imp.V.xor v6 v7
    let v9 ← clmul.imp.V.xor v8 t
    let v10 ← Array.index_usize m 1#usize
    let v11 ← Array.index_usize l 1#usize
    let v12 ← clmul.imp.V.xor v10 v11
    let v13 ← Array.index_usize h 1#usize
    let v14 ← clmul.imp.V.xor v12 v13
    let v15 ← Array.index_usize m 2#usize
    let v16 ← Array.index_usize h 2#usize
    let v17 ← clmul.imp.V.xor v15 v16
    let v18 ← clmul.imp.V.xor v17 t
    let v19 ← Array.index_usize h 1#usize
    let v20 ← Array.index_usize h 2#usize
    ok { c := (Array.make 7#usize [ v4, v5, v9, v14, v18, v19, v20 ]) }

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::mul_wide::slow]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.mul_wide.slow
  {D : Std.Usize} (a : field.E D) (b : field.E D) : Result (field.Wide D) := do
  field.wide false a b

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::mul_wide]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.mul_wide
  {D : Std.Usize} (self : field.E D) (b : field.E D) :
  Result (field.Wide D)
  := do
  let b1 ← clmul.hw
  if b1
  then field.wide true self b
  else field.E.mul_wide.slow self b

/-- [aggregate_verify::field::{impl core::ops::arith::Add<aggregate_verify::field::Wide<D>, aggregate_verify::field::Wide<D>> for aggregate_verify::field::Wide<D>}::add]: loop body 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.Wide.Insts.CoreOpsArithAddWideWide.add_loop.body
  {D : Std.Usize} (o : field.Wide D) (iter : core.ops.range.Range Std.Usize)
  (self : field.Wide D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Wide D))
    (field.Wide D))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done self)
  | some i =>
    let v ← Array.index_usize self.c i
    let v1 ← Array.index_usize o.c i
    let v2 ← clmul.imp.V.xor v v1
    let a ← Array.update self.c i v2
    ok (cont (iter1, { c := a }))

/-- [aggregate_verify::field::{impl core::ops::arith::Add<aggregate_verify::field::Wide<D>, aggregate_verify::field::Wide<D>> for aggregate_verify::field::Wide<D>}::add]: loop 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.Wide.Insts.CoreOpsArithAddWideWide.add_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (self : field.Wide D)
  (o : field.Wide D) :
  Result (field.Wide D)
  := do
  loop
    (fun (iter1, self1) =>
      field.Wide.Insts.CoreOpsArithAddWideWide.add_loop.body o iter1 self1)
    (iter, self)

/-- [aggregate_verify::field::{impl core::ops::arith::Add<aggregate_verify::field::Wide<D>, aggregate_verify::field::Wide<D>> for aggregate_verify::field::Wide<D>}::add]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.Insts.CoreOpsArithAddWideWide.add
  {D : Std.Usize} (self : field.Wide D) (o : field.Wide D) :
  Result (field.Wide D)
  := do
  let i ← if D = 3#usize
          then ok 3#usize
          else ok 7#usize
  field.Wide.Insts.CoreOpsArithAddWideWide.add_loop
    { start := 0#usize, «end» := i } self o

/-- [aggregate_verify::field::{impl core::ops::arith::AddAssign<aggregate_verify::field::Wide<D>> for aggregate_verify::field::Wide<D>}::add_assign]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.Insts.CoreOpsArithAddAssignWide.add_assign
  {D : Std.Usize} (self : field.Wide D) (o : field.Wide D) :
  Result (field.Wide D)
  := do
  field.Wide.Insts.CoreOpsArithAddWideWide.add self o

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::add_mul]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.add_mul
  {D : Std.Usize} (self : field.Wide D) (a : field.E D) (b : field.E D) :
  Result (field.Wide D)
  := do
  let w ← field.E.mul_wide a b
  field.Wide.Insts.CoreOpsArithAddAssignWide.add_assign self w

/-- [aggregate_verify::field::{impl core::ops::arith::Add<aggregate_verify::field::E<D>, aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::add]: loop body 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.E.Insts.CoreOpsArithAddEE.add_loop.body
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (o : field.E D)
  (r : Array Std.U64 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E D) × (Array
    Std.U64 D)) (Array Std.U64 D))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done r)
  | some i =>
    let i1 ← Array.index_usize o i
    let i2 ← Array.index_usize r i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update r i i3
    ok (cont (iter1, o, a))

/-- [aggregate_verify::field::{impl core::ops::arith::Add<aggregate_verify::field::E<D>, aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::add]: loop 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.E.Insts.CoreOpsArithAddEE.add_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (o : field.E D)
  (r : Array Std.U64 D) :
  Result (Array Std.U64 D)
  := do
  loop
    (fun (iter1, o1, r1) => field.E.Insts.CoreOpsArithAddEE.add_loop.body iter1
      o1 r1)
    (iter, o, r)

/-- [aggregate_verify::field::{impl core::ops::arith::Add<aggregate_verify::field::E<D>, aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::add]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.Insts.CoreOpsArithAddEE.add
  {D : Std.Usize} (self : field.E D) (o : field.E D) : Result (field.E D) := do
  let r ←
    field.E.Insts.CoreOpsArithAddEE.add_loop { start := 0#usize, «end» := D } o
      self
  ok r

/-- [aggregate_verify::field::{impl core::ops::arith::AddAssign<aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::add_assign]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.Insts.CoreOpsArithAddAssignE.add_assign
  {D : Std.Usize} (self : field.E D) (o : field.E D) : Result (field.E D) := do
  field.E.Insts.CoreOpsArithAddEE.add self o

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::zero]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.zero (D : Std.Usize) : Result (field.Wide D) := do
  let v ← clmul.V.zero
  let a := Array.repeat 7#usize v
  ok { c := a }

/-- [aggregate_verify::field::dot]: loop body 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.dot_loop.body
  (HW : Bool) {D : Std.Usize} (a : Slice (field.E D)) (b : Slice (field.E D))
  (iter : core.ops.range.Range Std.Usize) (s : field.Wide D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Wide D))
    (field.Wide D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let e ← Slice.index_usize a i
    let e1 ← Slice.index_usize b i
    let w ← field.wide HW e e1
    let s1 ← field.Wide.Insts.CoreOpsArithAddAssignWide.add_assign s w
    ok (cont (iter1, s1))

/-- [aggregate_verify::field::dot]: loop 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.dot_loop
  (HW : Bool) {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (a : Slice (field.E D)) (b : Slice (field.E D)) (s : field.Wide D) :
  Result (field.Wide D)
  := do
  loop
    (fun (iter1, s1) => field.dot_loop.body HW a b iter1 s1)
    (iter, s)

/-- [aggregate_verify::field::dot]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.dot
  (HW : Bool) {D : Std.Usize} (a : Slice (field.E D)) (b : Slice (field.E D)) :
  Result (field.E D)
  := do
  let s ← field.Wide.zero D
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let s1 ← field.dot_loop HW { start := 0#usize, «end» := i2 } a b s
  field.Wide.reduce_with HW s1

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::dot::slow]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.dot.slow
  {D : Std.Usize} (a : Slice (field.E D)) (b : Slice (field.E D)) :
  Result (field.E D)
  := do
  field.dot false a b

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::dot]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.dot
  {D : Std.Usize} (a : Slice (field.E D)) (b : Slice (field.E D)) :
  Result (field.E D)
  := do
  let b1 ← clmul.hw
  if b1
  then field.dot true a b
  else field.E.dot.slow a b

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::add_e]: loop body 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.Wide.add_e_loop.body
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (self : field.Wide D)
  (a : field.E D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Wide D) ×
    (field.E D)) (field.Wide D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let v ← Array.index_usize self.c i
    let i1 ← Array.index_usize a i
    let v1 ← clmul.imp.V.new i1 0#u64
    let v2 ← clmul.imp.V.xor v v1
    let a1 ← Array.update self.c i v2
    ok (cont (iter1, { c := a1 }, a))

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::add_e]: loop 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.Wide.add_e_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (self : field.Wide D)
  (a : field.E D) :
  Result (field.Wide D)
  := do
  loop
    (fun (iter1, self1, a1) => field.Wide.add_e_loop.body iter1 self1 a1)
    (iter, self, a)

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::add_e]:
    Source: 'aggregate/verify/src/field.rs' -/
@[reducible]
def _root_.aggregate_verify.field.Wide.add_e
  {D : Std.Usize} (self : field.Wide D) (a : field.E D) :
  Result (field.Wide D)
  := do
  field.Wide.add_e_loop { start := 0#usize, «end» := D } self a

/-- [aggregate_verify::field::mul]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.mul
  (HW : Bool) {D : Std.Usize} (a : field.E D) (b : field.E D) :
  Result (field.E D)
  := do
  let w ← field.wide HW a b
  field.Wide.reduce_with HW w

/-- [aggregate_verify::field::{impl core::ops::arith::Mul<aggregate_verify::field::E<D>, aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::mul::slow]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.MulEEE.mul.slow
  {D : Std.Usize} (a : field.E D) (b : field.E D) : Result (field.E D) := do
  field.mul false a b

/-- [aggregate_verify::field::{impl core::ops::arith::Mul<aggregate_verify::field::E<D>, aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::mul]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.Insts.CoreOpsArithMulEE.mul
  {D : Std.Usize} (self : field.E D) (b : field.E D) : Result (field.E D) := do
  let b1 ← clmul.hw
  if b1
  then field.mul true self b
  else field.MulEEE.mul.slow self b

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::from_k]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.from_k (D : Std.Usize) (k : Std.U64) : Result (field.E D) := do
  let r ← field.E.ZERO D
  let a ← Array.update r 0#usize k
  ok a

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::ONE]
    Source: 'aggregate/verify/src/field.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.field.E.ONE (D : Std.Usize) : Result (field.E D) := field.E.from_k D 1#u64

/-- [aggregate_verify::field::{impl core::clone::Clone for aggregate_verify::field::Wide<D>}::clone]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.Insts.CoreCloneClone.clone
  {D : Std.Usize} (self : field.Wide D) : Result (field.Wide D) := do
  ok self

/-- Trait implementation: [aggregate_verify::field::{impl core::clone::Clone for aggregate_verify::field::Wide<D>}]
    Source: 'aggregate/verify/src/field.rs' -/
@[reducible]
def _root_.aggregate_verify.field.Wide.Insts.CoreCloneClone (D : Std.Usize) : core.clone.Clone
  (field.Wide D) := {
  clone := field.Wide.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_verify::field::{impl core::clone::Clone for aggregate_verify::field::E<D>}]
    Source: 'aggregate/verify/src/field.rs' -/
@[reducible]
def _root_.aggregate_verify.field.E.Insts.CoreCloneClone (D : Std.Usize) : core.clone.Clone (field.E D)
  := {
  clone := field.E.Insts.CoreCloneClone.clone
}

/-- [aggregate_verify::field::wide_k]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.wide_k
  (HW : Bool) {D : Std.Usize} (a : field.E D) (k : Std.U64) :
  Result (field.Wide D)
  := do
  let p ← field.halves a
  let k1 ← clmul.imp.V.new k 0#u64
  let z ← clmul.V.zero
  let (a0, a1) := p
  let v ← clmul.V.mul HW 0#u8 a0 k1
  let v1 ← clmul.V.mul HW 1#u8 a0 k1
  let v2 ← clmul.V.mul HW 0#u8 a1 k1
  if D = 4#usize
  then
    let z1 ← clmul.V.mul HW 1#u8 a1 k1
    ok { c := (Array.make 7#usize [ v, v1, v2, z1, z, z, z ]) }
  else ok { c := (Array.make 7#usize [ v, v1, v2, z, z, z, z ]) }

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::mul_k_wide::slow]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.mul_k_wide.slow
  {D : Std.Usize} (a : field.E D) (k : Std.U64) : Result (field.Wide D) := do
  field.wide_k false a k

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::mul_k_wide]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.mul_k_wide
  {D : Std.Usize} (self : field.E D) (k : Std.U64) :
  Result (field.Wide D)
  := do
  let b ← clmul.hw
  if b
  then field.wide_k true self k
  else field.E.mul_k_wide.slow self k

/-- [aggregate_verify::field::{aggregate_verify::field::Wide<D>}::add_mul_k]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.Wide.add_mul_k
  {D : Std.Usize} (self : field.Wide D) (a : field.E D) (k : Std.U64) :
  Result (field.Wide D)
  := do
  let w ← field.E.mul_k_wide a k
  field.Wide.Insts.CoreOpsArithAddAssignWide.add_assign self w

/-- [aggregate_verify::field::{impl core::ops::arith::MulAssign<aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}::mul_assign]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.Insts.CoreOpsArithMulAssignE.mul_assign
  {D : Std.Usize} (self : field.E D) (o : field.E D) : Result (field.E D) := do
  field.E.Insts.CoreOpsArithMulEE.mul self o

/-- [aggregate_verify::field::eq_at]: loop body 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.eq_at_loop.body
  {D : Std.Usize} (r : Slice (field.E D)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : field.E D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.E D)) (field.E
    D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let i1 ← i >>> k
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let e ← Slice.index_usize r k
      let p1 ← field.E.Insts.CoreOpsArithMulAssignE.mul_assign p e
      ok (cont (iter1, p1))
    else
      let e ← Slice.index_usize r k
      let e1 ← field.E.ONE D
      let e2 ← field.E.Insts.CoreOpsArithAddEE.add e1 e
      let p1 ← field.E.Insts.CoreOpsArithMulAssignE.mul_assign p e2
      ok (cont (iter1, p1))

/-- [aggregate_verify::field::eq_at]: loop 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.eq_at_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (r : Slice (field.E D)) (i : Std.Usize) (p : field.E D) :
  Result (field.E D)
  := do
  loop
    (fun (iter1, p1) => field.eq_at_loop.body r i iter1 p1)
    (iter, p)

/-- [aggregate_verify::field::eq_at]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.eq_at
  {D : Std.Usize} (r : Slice (field.E D)) (i : Std.Usize) :
  Result (field.E D)
  := do
  let p ← field.E.ONE D
  let i1 := Slice.len r
  field.eq_at_loop { start := 0#usize, «end» := i1 } r i p

/-- [aggregate_verify::field::eq_table::fill]: loop body 1:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.eq_table.fill_loop0_loop0.body
  (HW : Bool) {D : Std.Usize} (x : field.E D) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : Slice (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (field.E D)))
    (Slice (field.E D)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let e ← Slice.index_usize t i
    let high ← field.mul HW e x
    let (e1, index_mut_back) ← Slice.index_mut_usize t i
    let e2 ← field.E.Insts.CoreOpsArithAddAssignE.add_assign e1 high
    let i1 ← half + i
    let t1 := index_mut_back e2
    let s ← Slice.update t1 i1 high
    ok (cont (iter1, s))

/-- [aggregate_verify::field::eq_table::fill]: loop 1:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.eq_table.fill_loop0_loop0
  (HW : Bool) {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (t : Slice (field.E D)) (x : field.E D) (half : Std.Usize) :
  Result (Slice (field.E D))
  := do
  loop
    (fun (iter1, t1) => field.eq_table.fill_loop0_loop0.body HW x half iter1
      t1)
    (iter, t)

/-- [aggregate_verify::field::eq_table::fill]: loop body 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.eq_table.fill_loop0.body
  (HW : Bool) {D : Std.Usize} (r : Slice (field.E D))
  (iter : core.ops.range.Range Std.Usize) (t : Slice (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (field.E D)))
    (Slice (field.E D)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let x ← Slice.index_usize r k
    let half ← 1#usize <<< k
    let t1 ←
      field.eq_table.fill_loop0_loop0 HW { start := 0#usize, «end» := half } t
        x half
    ok (cont (iter1, t1))

/-- [aggregate_verify::field::eq_table::fill]: loop 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.eq_table.fill_loop0
  (HW : Bool) {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (r : Slice (field.E D)) (t : Slice (field.E D)) :
  Result (Slice (field.E D))
  := do
  loop
    (fun (iter1, t1) => field.eq_table.fill_loop0.body HW r iter1 t1)
    (iter, t)

/-- [aggregate_verify::field::eq_table::fill]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.eq_table.fill
  (HW : Bool) {D : Std.Usize} (r : Slice (field.E D)) (t : Slice (field.E D)) :
  Result (Slice (field.E D))
  := do
  let i := Slice.len r
  field.eq_table.fill_loop0 HW { start := 0#usize, «end» := i } r t

/-- [aggregate_verify::field::eq_table::slow]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.eq_table.slow
  {D : Std.Usize} (r : Slice (field.E D)) (t : Slice (field.E D)) :
  Result (Slice (field.E D))
  := do
  field.eq_table.fill false r t

/-- [aggregate_verify::field::eq_table]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.eq_table
  {D : Std.Usize} (r : Slice (field.E D)) (scale : field.E D) :
  Result (alloc.vec.Vec (field.E D))
  := do
  let i := Slice.len r
  let i1 ← 1#usize <<< i
  let e ← field.E.ZERO D
  let v ← alloc.vec.from_elem (field.E.Insts.CoreCloneClone D) e i1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.E D))
      v 0#usize
  let v1 := index_mut_back scale
  let (t, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice (field.E
      D)) v1 ()
  let b ← clmul.hw
  if b
  then let t1 ← field.eq_table.fill true r t
       ok (index_mut_back1 t1)
  else let t1 ← field.eq_table.slow r t
       ok (index_mut_back1 t1)

/-- Trait implementation: [aggregate_verify::field::{impl core::cmp::PartialEq<aggregate_verify::field::E<D>> for aggregate_verify::field::E<D>}]
    Source: 'aggregate/verify/src/field.rs' -/
@[reducible]
impl_def field.E.Insts.CoreCmpPartialEqE (D : Std.Usize) : core.cmp.PartialEq
  (field.E D) (field.E D) := {
  eq := field.E.Insts.CoreCmpPartialEqE.eq
  ne := core.cmp.PartialEq.ne.trait_default (field.E.Insts.CoreCmpPartialEqE D)
}

/-- [aggregate_verify::field::kmul_const]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.kmul_const (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let (lo, hi) ← clmul.soft a b
  let i ← hi >>> 63#i32
  let i1 ← lift (hi ^^^ i)
  let i2 ← hi >>> 61#i32
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← hi >>> 60#i32
  let h ← lift (i3 ^^^ i4)
  let i5 ← lift (lo ^^^ h)
  let i6 ← h <<< 1#i32
  let i7 ← lift (i5 ^^^ i6)
  let i8 ← h <<< 3#i32
  let i9 ← lift (i7 ^^^ i8)
  let i10 ← h <<< 4#i32
  ok (i9 ^^^ i10)

/-- [aggregate_verify::field::kmul_slow]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.kmul_slow (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  field.kmul_const a b

/-- [aggregate_verify::field::kmul]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.kmul (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let b1 ← clmul.hw
  if b1
  then
    let v ← clmul.imp.V.new a 0#u64
    let v1 ← clmul.imp.V.new b 0#u64
    let p ← clmul.V.mul true 0#u8 v v1
    let v2 ← clmul.V.reduce_one true p
    let a1 ← clmul.imp.V.get v2
    Array.index_usize a1 0#usize
  else field.kmul_slow a b

/-- [aggregate_verify::field::mul_k]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.mul_k
  (HW : Bool) {D : Std.Usize} (a : field.E D) (k : Std.U64) :
  Result (field.E D)
  := do
  let w ← field.wide_k HW a k
  field.Wide.reduce_low HW w

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::mul_k::slow]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.mul_k.slow
  {D : Std.Usize} (a : field.E D) (k : Std.U64) : Result (field.E D) := do
  field.mul_k false a k

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::mul_k]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.mul_k
  {D : Std.Usize} (self : field.E D) (k : Std.U64) : Result (field.E D) := do
  let b ← clmul.hw
  if b
  then field.mul_k true self k
  else field.E.mul_k.slow self k

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::basis]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.basis (D : Std.Usize) (i : Std.Usize) : Result (field.E D) := do
  let r ← field.E.ZERO D
  let a ← Array.update r i 1#u64
  ok a

/-- [aggregate_verify::systems::ED]
    Source: 'aggregate/verify/src/systems.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.systems.ED : Std.Usize := 4#usize

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::join]: loop body 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.field.E.join_loop.body
  {D : Std.Usize} (w : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (r : Array Std.U64 D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 D))
    (Array Std.U64 D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let i1 := Slice.len w
    if i < i1
    then
      let i2 ← Slice.index_usize w i
      let a ← Array.update r i i2
      ok (cont (iter1, a))
    else ok (cont (iter1, r))

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::join]: loop 0:
    Source: 'aggregate/verify/src/field.rs' -/
@[rust_loop]
def _root_.aggregate_verify.field.E.join_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (r : Array Std.U64 D) :
  Result (Array Std.U64 D)
  := do
  loop
    (fun (iter1, r1) => field.E.join_loop.body w iter1 r1)
    (iter, r)

/-- [aggregate_verify::field::{aggregate_verify::field::E<D>}::join]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.E.join (D : Std.Usize) (w : Slice Std.U64) : Result (field.E D) := do
  let r := Array.repeat D 0#u64
  let r1 ← field.E.join_loop { start := 0#usize, «end» := D } w r
  ok r1

/-- [aggregate_verify::field::kmul_x]:
    Source: 'aggregate/verify/src/field.rs' -/
def _root_.aggregate_verify.field.kmul_x (a : Std.U64) : Result Std.U64 := do
  let i ← a <<< 1#i32
  let i1 ← a >>> 63#i32
  let i2 ← core.num.U64.wrapping_neg i1
  let i3 ← lift (i2 &&& 27#u64)
  ok (i ^^^ i3)

end aggregate_verify
