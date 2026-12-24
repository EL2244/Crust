-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.AllocSrcVecMod
import Rust.OutsideTables.Funs.Four
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::forms::{impl core::ops::drop::Drop for outside_tables::forms::Both}::drop]: loop body 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.Both.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let a ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) k
    let v1 := index_mut_back a
    ok (cont (iter1, v1))

/-- [outside_tables::forms::{impl core::ops::drop::Drop for outside_tables::forms::Both}::drop]: loop 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.Both.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, v1) => forms.Both.Insts.CoreOpsDropDrop.drop_loop.body iter1
      v1)
    (iter, v)

/-- [outside_tables::forms::{impl core::ops::drop::Drop for outside_tables::forms::Both}::drop]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.Both.Insts.CoreOpsDropDrop.drop
  (self : forms.Both) : Result forms.Both := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.p
  let i := alloc.vec.Vec.len self.k
  let v1 ←
    forms.Both.Insts.CoreOpsDropDrop.drop_loop { start := 0#usize, «end» := i }
      self.k
  ok { p := v, k := v1 }

/-- [outside_tables::forms::{impl core::default::Default for outside_tables::forms::Both}::default]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.Both.Insts.CoreDefaultDefault.default : Result forms.Both := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.k.K
  ok { p := v, k := v1 }

/-- [outside_tables::forms::{impl core::clone::Clone for outside_tables::forms::Both}::clone]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.Both.Insts.CoreCloneClone.clone
  (self : forms.Both) : Result forms.Both := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.p
  let v1 ← alloc.vec.CloneVec.clone seed_engine.k.K.Insts.CoreCloneClone self.k
  ok { p := v, k := v1 }

/-- Trait implementation: [outside_tables::forms::{impl core::clone::Clone for outside_tables::forms::Both}]
    Source: 'outside-tables/src/forms.rs' -/
@[reducible]
def _root_.outside_tables.forms.Both.Insts.CoreCloneClone : core.clone.Clone forms.Both := {
  clone := forms.Both.Insts.CoreCloneClone.clone
}

/-- [outside_tables::forms::{impl core::ops::drop::Drop for outside_tables::forms::Enrolled}::drop]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.Enrolled.Insts.CoreOpsDropDrop.drop
  (self : forms.Enrolled) : Result forms.Enrolled := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.s1
  ok { self with s1 := v }

/-- [outside_tables::forms::{outside_tables::forms::Both}::add]: loop body 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.Both.add_loop0.body
  (v : alloc.vec.Vec Std.U64) (weight : (Std.U64 × seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize) (self : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    (forms.Both × (Std.U64 × seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, weight))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.p i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let (i3, _) := weight
    let i4 ← seed_engine.large.mul i2 i3
    let i5 ← seed_engine.large.add i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.p i
    let v1 := index_mut_back i5
    ok (cont (iter1, { self with p := v1 }))

/-- [outside_tables::forms::{outside_tables::forms::Both}::add]: loop 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.Both.add_loop0
  (iter : core.ops.range.Range Std.Usize) (self : forms.Both)
  (v : alloc.vec.Vec Std.U64) (weight : (Std.U64 × seed_engine.k.K)) :
  Result (forms.Both × (Std.U64 × seed_engine.k.K))
  := do
  loop
    (fun (iter1, self1) => forms.Both.add_loop0.body v weight iter1 self1)
    (iter, self)

/-- [outside_tables::forms::{outside_tables::forms::Both}::add]: loop body 1:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.Both.add_loop1.body
  (v : alloc.vec.Vec seed_engine.k.K) (weight : (Std.U64 × seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize) (self : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) self.k i
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let (_, k2) := weight
    let k3 ← seed_engine.k.K.times k1 k2
    let k4 ← seed_engine.k.K.plus k k3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) self.k i
    let v1 := index_mut_back k4
    ok (cont (iter1, { self with k := v1 }))

/-- [outside_tables::forms::{outside_tables::forms::Both}::add]: loop 1:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.Both.add_loop1
  (iter : core.ops.range.Range Std.Usize) (self : forms.Both)
  (v : alloc.vec.Vec seed_engine.k.K) (weight : (Std.U64 × seed_engine.k.K)) :
  Result forms.Both
  := do
  loop
    (fun (iter1, self1) => forms.Both.add_loop1.body v weight iter1 self1)
    (iter, self)

/-- [outside_tables::forms::{outside_tables::forms::Both}::add]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.Both.add
  (self : forms.Both) (x : forms.Both) (weight : (Std.U64 × seed_engine.k.K)) :
  Result forms.Both
  := do
  let i := alloc.vec.Vec.len x.p
  let (self1, weight1) ←
    forms.Both.add_loop0 { start := 0#usize, «end» := i } self x.p weight
  let i1 := alloc.vec.Vec.len x.k
  forms.Both.add_loop1 { start := 0#usize, «end» := i1 } self1 x.k weight1

/-- [outside_tables::forms::KEY_PRODUCTS]
    Source: 'outside-tables/src/forms.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.forms.KEY_PRODUCTS : Result (Array Std.Usize 2#usize) := do
  let i ← 4#usize * frazil.profile.GAMMA
  ok (Array.make 2#usize [ i, 0#usize ])

/-- [outside_tables::forms::KEY_WIRES]
    Source: 'outside-tables/src/forms.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.forms.KEY_WIRES : Result (Array Std.Usize 2#usize) := do
  let i ← frazil.profile.GAMMA + 4#usize
  ok (Array.make 2#usize [ i, 1#usize ])

/-- [outside_tables::forms::{outside_tables::forms::Both}::zeros]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.Both.zeros (lens : Array Std.Usize 2#usize) : Result forms.Both := do
  let i ← Array.index_usize lens 0#usize
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 ← Array.index_usize lens 1#usize
  let v1 ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i1
  ok { p := v, k := v1 }

/-- [outside_tables::forms::respond]: loop body 1:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.respond_loop0_loop0.body
  (a : Array Std.I64 256#usize) (s1 : Slice Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← i + 256#usize
    let i2 ← i1 - k
    let i3 ← i2 % 256#usize
    let i4 ← i / 256#usize
    let i5 ← i4 * 256#usize
    let «from» ← i3 + i5
    let i6 ← i % 256#usize
    let i7 ← Array.index_usize a k
    let i8 ←
      if (i6 >= k) = (i7 > 0#i64)
      then
        do
        let i9 ← Slice.index_usize «to» i
        let i10 ← Slice.index_usize s1 «from»
        mldsa.ring.add i9 i10
      else
        do
        let i9 ← Slice.index_usize «to» i
        let i10 ← Slice.index_usize s1 «from»
        mldsa.ring.sub i9 i10
    let s ← Slice.update «to» i i8
    ok (cont (iter1, s))

/-- [outside_tables::forms::respond]: loop 1:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.respond_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (s1 : Slice Std.U32) («to» : Slice Std.U32) (k : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => forms.respond_loop0_loop0.body a s1 k iter1 to1)
    (iter, «to»)

/-- [outside_tables::forms::respond]: loop body 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.respond_loop0.body
  (pick : moulin_core.pick.Pick) (s1 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some k =>
    let i ← Array.index_usize pick.c k
    let i1 ← if i = 0#i64
             then ok 0#usize
             else ok (Slice.len «to»)
    let to1 ←
      forms.respond_loop0_loop0 { start := 0#usize, «end» := i1 } pick.c s1
        «to» k
    ok (cont (iter1, to1))

/-- [outside_tables::forms::respond]: loop 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (s1 : Slice Std.U32) («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => forms.respond_loop0.body pick s1 iter1 to1)
    (iter, «to»)

/-- [outside_tables::forms::respond]:
    Source: 'outside-tables/src/forms.rs' -/
@[reducible]
def _root_.outside_tables.forms.respond
  (pick : moulin_core.pick.Pick) (s1 : Slice Std.U32) («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  forms.respond_loop0 { start := 0#usize, «end» := 256#usize } pick s1 «to»

/-- [outside_tables::forms::answer]: loop body 1:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.answer_loop0_loop0.body
  (kit : Array forms.Both 2#usize) (i : Std.Usize)
  (product : Array Std.U64 6#usize) (iter : core.ops.range.Range Std.Usize)
  (out : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← Array.index_usize product c
    let b ← Array.index_usize kit 1#usize
    let i2 ← 6#usize * i
    let i3 ← 4#usize + i2
    let i4 ← i3 + c
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
        b.p i4
    let i6 ← seed_engine.large.add i1 i5
    let i7 ← 6#usize * i
    let i8 ← i7 + c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.p i8
    let v := index_mut_back i6
    ok (cont (iter1, { out with p := v }))

/-- [outside_tables::forms::answer]: loop 1:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.answer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (kit : Array forms.Both 2#usize)
  (out : forms.Both) (i : Std.Usize) (product : Array Std.U64 6#usize) :
  Result forms.Both
  := do
  loop
    (fun (iter1, out1) => forms.answer_loop0_loop0.body kit i product iter1
      out1)
    (iter, out)

/-- [outside_tables::forms::answer]: loop body 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.answer_loop0.body
  (e : forms.Both) (kit : Array forms.Both 2#usize)
  (iter : core.ops.range.Range Std.Usize) (out : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    (forms.Both × forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, out))
  | some i =>
    let b ← Array.index_usize kit 0#usize
    let i1 ← 8#usize * i
    let i2 ← 5#usize + i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) b.p { start := i2 }
    let s1 := alloc.vec.Vec.deref e.p
    let product ← four.circ s s1
    let out1 ←
      forms.answer_loop0_loop0 { start := 0#usize, «end» := 6#usize } kit out i
        product
    ok (cont (iter1, out1))

/-- [outside_tables::forms::answer]: loop 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.answer_loop0
  (iter : core.ops.range.Range Std.Usize) (e : forms.Both)
  (kit : Array forms.Both 2#usize) (out : forms.Both) :
  Result (forms.Both × forms.Both)
  := do
  loop
    (fun (iter1, out1) => forms.answer_loop0.body e kit iter1 out1)
    (iter, out)

/-- [outside_tables::forms::answer]: loop body 2:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.answer_loop1.body
  (e : forms.Both) (kit : Array forms.Both 2#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let b ← Array.index_usize kit 0#usize
    let i1 ← 1#usize + i
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) b.k i1
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) e.k 0#usize
    let k2 ← seed_engine.k.K.times k k1
    let b1 ← Array.index_usize kit 1#usize
    let k3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) b1.k i
    let k4 ← seed_engine.k.K.plus k2 k3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let v1 := index_mut_back k4
    ok (cont (iter1, v1))

/-- [outside_tables::forms::answer]: loop 2:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.answer_loop1
  (iter : core.ops.range.Range Std.Usize) (e : forms.Both)
  (kit : Array forms.Both 2#usize) (v : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, v1) => forms.answer_loop1.body e kit iter1 v1)
    (iter, v)

/-- [outside_tables::forms::answer]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.answer
  (p : profile.Profile) (e : forms.Both) (kit : Array forms.Both 2#usize) :
  Result forms.Both
  := do
  let i ← profile.Profile.keepers p
  let i1 ← 6#usize * i
  let i2 ← profile.Profile.keepers p
  let i3 ← 2#usize * i2
  let out ← forms.Both.zeros (Array.make 2#usize [ i1, i3 ])
  let i4 ← profile.Profile.keepers p
  let (e1, out1) ←
    forms.answer_loop0 { start := 0#usize, «end» := i4 } e kit out
  let i5 := alloc.vec.Vec.len out1.k
  let v ← forms.answer_loop1 { start := 0#usize, «end» := i5 } e1 kit out1.k
  ok { out1 with k := v }

/-- [outside_tables::forms::number]: loop body 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.number_loop.body
  (pick : moulin_core.pick.Pick) (u : Slice Std.U64) (gamma : Slice Std.U64)
  («at» : Std.Usize) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (iter2, x, «by») ←
      if i < 256#usize
      then
        do
        let i1 ← width * i
        let i2 ← i1 + «at»
        let i3 ← Slice.index_usize u i2
        let i4 ← Array.index_usize pick.c i
        ok (iter1, i3, i4)
      else
        do
        let i1 ← i - 256#usize
        let i2 ← width * i1
        let i3 ← i2 + «at»
        let i4 ← Slice.index_usize gamma i3
        let i5 ← i - 256#usize
        let i6 ← Array.index_usize pick.cc i5
        let i7 ← if i = 256#usize
                 then ok 1#i64
                 else ok 2#i64
        let i8 ← i6 * i7
        ok (iter1, i4, i8)
    let x1 ←
      if «by» < 0#i64
      then do
           let i1 ← seed_engine.large.P
           ok (core.num.U64.wrapping_sub i1 x)
      else ok x
    let i1 ← core.num.I64.unsigned_abs «by»
    let i2 ← lift (core.num.U64.wrapping_mul x1 i1)
    let sum1 ← lift (core.num.U64.wrapping_add sum i2)
    ok (cont (iter2, sum1))

/-- [outside_tables::forms::number]: loop 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.number_loop
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (u : Slice Std.U64) (gamma : Slice Std.U64) («at» : Std.Usize)
  (width : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => forms.number_loop.body pick u gamma «at» width iter1
      sum1)
    (iter, sum)

/-- [outside_tables::forms::number]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.number
  (pick : moulin_core.pick.Pick) (u : Slice Std.U64) (gamma : Slice Std.U64)
  (p : (Std.Usize × Std.Usize)) :
  Result Std.U64
  := do
  let («at», width) := p
  let i ← 256#usize + frazil.profile.GAMMA
  let sum ←
    forms.number_loop { start := 0#usize, «end» := i } pick u gamma «at» width
      0#u64
  let i1 ← lift (UScalar.cast .U128 sum)
  seed_engine.large.reduce i1

/-- [outside_tables::forms::open]: loop body 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop_body]
def _root_.outside_tables.forms.open_loop.body
  (pick : moulin_core.pick.Pick) (d : Std.U64) (lu : Slice Std.U64)
  (key1 : forms.Enrolled) (kit : Array forms.Both 2#usize)
  (iter : core.ops.range.Range Std.Usize) (out : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    (forms.Enrolled × forms.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (key1, out))
  | some c =>
    let s := alloc.vec.Vec.deref key1.products.p
    let i ← forms.number pick lu s (c, 4#usize)
    let b ← Array.index_usize kit 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) b.p c
    let sum ← seed_engine.large.add i i1
    let i2 ← frazil.profile.GAMMA + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        key1.wires.p i2
    let i4 ← seed_engine.large.mul d i3
    let b1 ← Array.index_usize kit 0#usize
    let i5 ← 1#usize + c
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
        b1.p i5
    let i7 ← seed_engine.large.add i4 i6
    let i8 ← seed_engine.large.sub sum i7
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.p c
    let v := index_mut_back i8
    ok (cont (iter1, { out with p := v }))

/-- [outside_tables::forms::open]: loop 0:
    Source: 'outside-tables/src/forms.rs' -/
@[rust_loop]
def _root_.outside_tables.forms.open_loop
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (d : Std.U64) (lu : Slice Std.U64) (key1 : forms.Enrolled)
  (kit : Array forms.Both 2#usize) (out : forms.Both) :
  Result (forms.Enrolled × forms.Both)
  := do
  loop
    (fun (iter1, out1) => forms.open_loop.body pick d lu key1 kit iter1 out1)
    (iter, out)

/-- [outside_tables::forms::open]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.open
  (p : profile.Profile) (pick : moulin_core.pick.Pick) (d : Std.U64)
  (lu : Slice Std.U64) (key1 : forms.Enrolled) (kit : Array forms.Both 2#usize)
  :
  Result forms.Both
  := do
  let out ← forms.Both.zeros (Array.make 2#usize [ 4#usize, 1#usize ])
  let (key2, out1) ←
    forms.open_loop { start := 0#usize, «end» := 4#usize } pick d lu key1 kit
      out
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      key2.wires.k 0#usize
  let b ← Array.index_usize kit 1#usize
  let i ← profile.Profile.keepers p
  let i1 ← 2#usize * i
  let i2 ← frazil.profile.Profile.first_cell p.inner d
  let i3 ← i1 + i2
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      b.k i3
  let k2 ← seed_engine.k.K.plus k k1
  let b1 ← Array.index_usize kit 0#usize
  let k3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      b1.k 0#usize
  let k4 ← seed_engine.k.K.plus k2 k3
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) out1.k 0#usize
  let v := index_mut_back k4
  ok { out1 with k := v }

/-- [outside_tables::forms::mask]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.mask
  (pick : moulin_core.pick.Pick) (u : Slice Std.U64) (key1 : forms.Enrolled)
  (wires : forms.Both) :
  Result Std.U64
  := do
  let s := alloc.vec.Vec.deref key1.wires.p
  let i ← forms.number pick u s (0#usize, 1#usize)
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
      wires.p 0#usize
  seed_engine.large.add i i1

/-- Trait implementation: [outside_tables::forms::{impl core::default::Default for outside_tables::forms::Both}]
    Source: 'outside-tables/src/forms.rs' -/
@[reducible]
def _root_.outside_tables.forms.Both.Insts.CoreDefaultDefault : core.default.Default forms.Both := {
  default := forms.Both.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [outside_tables::forms::{impl core::ops::drop::Drop for outside_tables::forms::Both}]
    Source: 'outside-tables/src/forms.rs' -/
@[reducible]
def _root_.outside_tables.forms.Both.Insts.CoreOpsDropDrop : core.ops.drop.Drop forms.Both := {
  drop := forms.Both.Insts.CoreOpsDropDrop.drop
}

/-- [outside_tables::forms::{impl core::default::Default for outside_tables::forms::Enrolled}::default]:
    Source: 'outside-tables/src/forms.rs' -/
def _root_.outside_tables.forms.Enrolled.Insts.CoreDefaultDefault.default
  : Result forms.Enrolled := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let b ← forms.Both.Insts.CoreDefaultDefault.default
  let b1 ← forms.Both.Insts.CoreDefaultDefault.default
  ok { s1 := v, wires := b, products := b1 }

/-- Trait implementation: [outside_tables::forms::{impl core::default::Default for outside_tables::forms::Enrolled}]
    Source: 'outside-tables/src/forms.rs' -/
@[reducible]
def _root_.outside_tables.forms.Enrolled.Insts.CoreDefaultDefault : core.default.Default
  forms.Enrolled := {
  default := forms.Enrolled.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [outside_tables::forms::{impl core::ops::drop::Drop for outside_tables::forms::Enrolled}]
    Source: 'outside-tables/src/forms.rs' -/
@[reducible]
def _root_.outside_tables.forms.Enrolled.Insts.CoreOpsDropDrop : core.ops.drop.Drop forms.Enrolled
  := {
  drop := forms.Enrolled.Insts.CoreOpsDropDrop.drop
}

end outside_tables
