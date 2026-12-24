-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::wire::rows]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.rows_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (form : moulin_core.pack.Vector)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) out
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows
    let i ← form.count * j
    let i1 ← j + 1#usize
    let i2 ← form.count * i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice F) v1
        { start := i, «end» := i2 }
    let v2 ←
      moulin_core.pack.Vector.write_values moulin_corefieldScalarInst form v s
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [moulin_majority::wire::rows]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.rows_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (form : moulin_core.pack.Vector)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F))
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => wire.rows_loop.body moulin_corefieldScalarInst form
      rows iter1 out1)
    (iter, out)

/-- [moulin_majority::wire::rows]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.rows
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (group1 : group.Group) (form : moulin_core.pack.Vector)
  (vector : Slice Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new
      F)
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let v1 ← moulin_core.pack.read_into moulin_corefieldScalarInst vector v
  let values1 := deref_mut_back v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) values1
  let s := alloc.vec.Vec.deref v2
  let s1 := alloc.vec.Vec.deref group1.old
  let rows ←
    moulin_core.shamir.symbols moulin_corefieldScalarInst s s1 group1.f
  let i := alloc.vec.Vec.len group1.old
  let i1 ← moulin_core.pack.Vector.len form
  let i2 ← i * i1
  let v3 := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let i3 := alloc.vec.Vec.len group1.old
  wire.rows_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i3 }
    form rows out

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::symbols]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.symbols
  (self : wire.Field) (group1 : group.Group) :
  Result moulin_core.pack.Vector
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) self.entry 0#usize
  let vector ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.pack.Vector) v 0#usize
  let i ← moulin_core.shamir.groups vector.count group1.f
  ok { vector with count := i }

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::spread]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.spread
  (self : wire.Field) (group1 : group.Group) (vector : Slice Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let form ← wire.Field.symbols self group1
  let i ← moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  if form.modulus = i
  then
    wire.rows moulin_core.field.Fp.Insts.Moulin_coreFieldScalar group1 form
      vector
  else
    wire.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar group1 form
      vector

/-- [moulin_majority::wire::{impl core::cmp::PartialEq<moulin_majority::wire::Route> for moulin_majority::wire::Route}::eq]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
  (self : wire.Route) (other : wire.Route) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::tagged]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.tagged (self : wire.Field) : Result Bool := do
  let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq self.route wire.Route.Echo
  if b
  then ok true
  else wire.Route.Insts.CoreCmpPartialEqRoute.eq self.route wire.Route.Spread

/-- [moulin_majority::wire::TAG]
    Source: 'moulin/majority/src/wire.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.wire.TAG : Std.Usize := 32#usize

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::tags]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.tags
  (self : wire.Field) (i : Std.Usize) : Result Std.Usize := do
  let b ← wire.Field.tagged self
  if b
  then
    let s := alloc.vec.Vec.deref self.from
    let b1 ← group.has s i
    if b1
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.to i
      let i1 := alloc.vec.Vec.len v
      wire.TAG * i1
    else ok 0#usize
  else ok 0#usize

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::sent]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Field.sent_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some _ =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) v i
    let s := alloc.vec.Vec.deref v1
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::sent]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Field.sent_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) (i : Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.Field.sent_loop.body v i iter1 form1)
    (iter, form)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::sent]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.sent
  (self : wire.Field) (i : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq self.route wire.Route.Hand
  let times ←
    if b
    then
      do
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.to i
      ok (alloc.vec.Vec.len v)
    else ok 1#usize
  let s := alloc.vec.Vec.deref self.from
  let b1 ← group.has s i
  let i1 ← if b1
           then ok times
           else ok 0#usize
  wire.Field.sent_loop { start := 0#usize, «end» := i1 } self.entry i
    (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::at]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Cut.at (self : wire.Cut) (n : Std.Usize) : Result (Slice Std.U8) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.bytes
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts n
  let i1 ← n + 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i, «end» := i2 }

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::entry]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Landed.entry_loop.body
  (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (iter : core.ops.range.Range Std.Usize) (start : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done start)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) v1 i
    let s1 := alloc.vec.Vec.deref v2
    let i1 ← moulin_core.pack.len s1
    let start1 ← start + i1
    ok (cont (iter1, start1))

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::entry]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Landed.entry_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (start : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, start1) => wire.Landed.entry_loop.body v v1 iter1 start1)
    (iter, start)

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::entry]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Landed.entry
  (self : wire.Landed) (n : Std.Usize) (i : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let field ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields n
  let s := alloc.vec.Vec.deref field.from
  let i1 ← group.position s i
  let start ←
    wire.Landed.entry_loop { start := 0#usize, «end» := i1 } field.from
      field.entry 0#usize
  let s1 ← wire.Cut.at self.common n
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) field.entry i
  let s2 := alloc.vec.Vec.deref v
  let i2 ← moulin_core.pack.len s2
  let i3 ← start + i2
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) s1 { start, «end» := i3 }

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::piece]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Landed.piece
  (self : wire.Landed) (n : Std.Usize) (s : Std.Usize) (bytes : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let s1 ← wire.Cut.at self.private n
  let i ← bytes * s
  let i1 ← s + 1#usize
  let i2 ← bytes * i1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) s1 { start := i, «end» := i2 }

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::sources]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Field.sources_loop.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let s := alloc.vec.Vec.deref v2
    let b ← group.has s j
    if b
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          i
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::sources]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Field.sources_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (j : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => wire.Field.sources_loop.body v v1 j iter1 out1)
    (iter, out)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::sources]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.sources
  (self : wire.Field) (j : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.from
  wire.Field.sources_loop { start := 0#usize, «end» := i } self.from 
    self.to j (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::wire::HEAD]
    Source: 'moulin/majority/src/wire.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.wire.HEAD : Std.Usize := 4#usize

/-- [moulin_majority::wire::parts]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.parts
  (incoming : Slice Std.U8) : Result (Array Std.Usize 2#usize) := do
  let i := Slice.len incoming
  let head ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i wire.HEAD
  let length := Array.repeat 4#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) length
      { «end» := head }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) incoming { «end» := head }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let length1 := index_mut_back s2
  let i1 ← lift (core.num.U32.from_le_bytes length1)
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 := Slice.len incoming
  let i4 ← i3 - head
  let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i4
  let i6 ← head + i5
  ok (Array.make 2#usize [ head, i6 ])

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::of]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Cut.of_loop.body
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec moulin_core.pack.Vector)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    moulin_core.pack.Vector) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, starts))
  | some i =>
    let v ← Slice.index_usize forms i
    let s := alloc.vec.Vec.deref v
    let all1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone all s
    let s1 := alloc.vec.Vec.deref all1
    let i1 ← moulin_core.pack.len s1
    let starts1 ← alloc.vec.Vec.push starts i1
    ok (cont (iter1, all1, starts1))

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::of]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Cut.of_loop
  (iter : core.ops.range.Range Std.Usize)
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector))
  (all : alloc.vec.Vec moulin_core.pack.Vector)
  (starts : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.pack.Vector) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, all1, starts1) => wire.Cut.of_loop.body forms iter1 all1
      starts1)
    (iter, all, starts)

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::of]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Cut.of
  (forms : Slice (alloc.vec.Vec moulin_core.pack.Vector))
  (bytes : Slice Std.U8) :
  Result (Option wire.Cut)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 0#usize ]))
  let starts ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
  let i := Slice.len forms
  let (all, starts1) ←
    wire.Cut.of_loop { start := 0#usize, «end» := i } forms (alloc.vec.Vec.new
      moulin_core.pack.Vector) starts
  let s1 := alloc.vec.Vec.deref all
  let b ← moulin_core.pack.fits s1 bytes
  if b
  then
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v
    ok (some { bytes := s2, starts := starts1 })
  else ok none

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::piece]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.piece
  (self : wire.Field) (group1 : group.Group) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  match self.route with
  | wire.Route.List => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
  | wire.Route.Echo =>
    let v ← moulin_core.pack.Vector.bytes wire.TAG
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone s
  | wire.Route.Sum => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
  | wire.Route.Hand =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) self.entry 0#usize
    alloc.vec.CloneVec.clone moulin_core.pack.Vector.Insts.CoreCloneClone v
  | wire.Route.Spread =>
    let v ← wire.Field.symbols self group1
    let v1 ← moulin_core.pack.Vector.bytes wire.TAG
    let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
    alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone s
  | wire.Route.Tell => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
  | wire.Route.Word => ok (alloc.vec.Vec.new moulin_core.pack.Vector)
  | wire.Route.Give => ok (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::private]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Field.private_loop.body
  (piece : alloc.vec.Vec moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some _ =>
    let s := alloc.vec.Vec.deref piece
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::private]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Field.private_loop
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector)
  (piece : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.Field.private_loop.body piece iter1 form1)
    (iter, form)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::private]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.private
  (self : wire.Field) (group1 : group.Group) (j : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) self.given j
  let form ←
    alloc.vec.CloneVec.clone moulin_core.pack.Vector.Insts.CoreCloneClone v
  let piece ← wire.Field.piece self group1
  let v1 ← wire.Field.sources self j
  let i := alloc.vec.Vec.len v1
  wire.Field.private_loop { start := 0#usize, «end» := i } form piece

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::common]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Field.common_loop0.body
  (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) v1 i1
    let s := alloc.vec.Vec.deref v2
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::common]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Field.common_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.Field.common_loop0.body v v1 iter1 form1)
    (iter, form)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::common]: loop body 1:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Field.common_loop1.body
  (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) v1 i1
    let s := alloc.vec.Vec.deref v2
    let form1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone form s
    ok (cont (iter1, form1))

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::common]: loop 1:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Field.common_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (form : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, form1) => wire.Field.common_loop1.body v v1 iter1 form1)
    (iter, form)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::common]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.common
  (self : wire.Field) : Result (alloc.vec.Vec moulin_core.pack.Vector) := do
  let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq self.route wire.Route.List
  if b
  then
    let i := alloc.vec.Vec.len self.from
    wire.Field.common_loop0 { start := 0#usize, «end» := i } self.from
      self.entry (alloc.vec.Vec.new moulin_core.pack.Vector)
  else
    let b1 ←
      wire.Route.Insts.CoreCmpPartialEqRoute.eq self.route wire.Route.Echo
    if b1
    then
      let i := alloc.vec.Vec.len self.from
      wire.Field.common_loop1 { start := 0#usize, «end» := i } self.from
        self.entry (alloc.vec.Vec.new moulin_core.pack.Vector)
    else
      let b2 ←
        wire.Route.Insts.CoreCmpPartialEqRoute.eq self.route wire.Route.Sum
      if b2
      then
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec moulin_core.pack.Vector)) self.entry 0#usize
        let s := alloc.vec.Vec.deref v
        alloc.vec.Vec.extend_from_slice
          moulin_core.pack.Vector.Insts.CoreCloneClone (alloc.vec.Vec.new
          moulin_core.pack.Vector) s
      else
        let b3 ←
          wire.Route.Insts.CoreCmpPartialEqRoute.eq self.route wire.Route.Word
        if b3
        then
          let v ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec moulin_core.pack.Vector)) self.entry 0#usize
          let s := alloc.vec.Vec.deref v
          alloc.vec.Vec.extend_from_slice
            moulin_core.pack.Vector.Insts.CoreCloneClone (alloc.vec.Vec.new
            moulin_core.pack.Vector) s
        else ok (alloc.vec.Vec.new moulin_core.pack.Vector)

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::cut]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Landed.cut_loop.body
  (fields : alloc.vec.Vec wire.Field) (group1 : group.Group) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (own : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.pack.Vector)) × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.pack.Vector))) ((alloc.vec.Vec (alloc.vec.Vec
    moulin_core.pack.Vector)) × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.pack.Vector))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, own))
  | some n =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields n
    let v ← wire.Field.common f
    let all1 ← alloc.vec.Vec.push all v
    let i ← group.Group.size group1
    if j < i
    then
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          fields n
      let v1 ← wire.Field.private f1 group1 j
      let own1 ← alloc.vec.Vec.push own v1
      ok (cont (iter1, all1, own1))
    else
      let own1 ←
        alloc.vec.Vec.push own (alloc.vec.Vec.new moulin_core.pack.Vector)
      ok (cont (iter1, all1, own1))

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::cut]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Landed.cut_loop
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field)
  (group1 : group.Group) (j : Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (own : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) ×
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)))
  := do
  loop
    (fun (iter1, all1, own1) => wire.Landed.cut_loop.body fields group1 j iter1
      all1 own1)
    (iter, all, own)

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::cut]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Landed.cut
  (fields : alloc.vec.Vec wire.Field) (group1 : group.Group) (j : Std.Usize)
  (incoming : Slice Std.U8) :
  Result (Option wire.Landed)
  := do
  let a ← wire.parts incoming
  let start ← Array.index_usize a 0#usize
  let «end» ← Array.index_usize a 1#usize
  let i := alloc.vec.Vec.len fields
  let (all, own) ←
    wire.Landed.cut_loop { start := 0#usize, «end» := i } fields group1 j
      (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.pack.Vector))
      (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.pack.Vector))
  let s := alloc.vec.Vec.deref all
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) incoming { start, «end» }
  let o ← wire.Cut.of s s1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 := alloc.vec.Vec.deref own
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) incoming
        { start := «end» }
    let o1 ← wire.Cut.of s2 s3
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (some { fields, common := val, «private» := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        wire.Landed residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      wire.Landed residual

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::all]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Cut.all (self : wire.Cut) : Result (Slice Std.U8) := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.bytes
  ok (alloc.vec.Vec.deref v)

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::message]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Cut.message_loop.body
  (fields : Slice wire.Field) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.pack.Vector))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.pack.Vector)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some n =>
    let f ← Slice.index_usize fields n
    let v ← wire.Field.sent f i
    let forms1 ← alloc.vec.Vec.push forms v
    let f1 ← Slice.index_usize fields n
    let i1 ← wire.Field.tags f1 i
    let v1 ← moulin_core.pack.Vector.bytes i1
    let s ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
    let v2 ←
      alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone s
    let forms2 ← alloc.vec.Vec.push forms1 v2
    ok (cont (iter1, forms2))

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::message]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Cut.message_loop
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (i : Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  loop
    (fun (iter1, forms1) => wire.Cut.message_loop.body fields i iter1 forms1)
    (iter, forms)

/-- [moulin_majority::wire::{moulin_majority::wire::Cut}::message]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Cut.message
  (fields : Slice wire.Field) (i : Std.Usize) (bytes : Slice Std.U8) :
  Result (Option wire.Cut)
  := do
  let i1 := Slice.len fields
  let forms ←
    wire.Cut.message_loop { start := 0#usize, «end» := i1 } fields i
      (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.pack.Vector))
  let s := alloc.vec.Vec.deref forms
  wire.Cut.of s bytes

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::values]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Landed.values
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : wire.Landed) (n : Std.Usize) (v : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields n
  let form ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) f.entry 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.pack.Vector) form { «end» := v }
  let start ← moulin_core.pack.len s
  let s1 ← wire.Cut.at self.common n
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.pack.Vector) form v
  let i ← moulin_core.pack.Vector.len v1
  let i1 ← start + i
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) s1 { start, «end» := i1 }
  moulin_core.pack.read_values moulin_corefieldScalarInst s2

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::new]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Field.new_loop.body
  («to» : Slice Std.Usize) (form : Slice moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (targets : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.pack.Vector)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.Usize)) × (alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)))
    ((alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.pack.Vector))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entry, targets, given))
  | some i =>
    let v ←
      alloc.slice.Slice.to_vec moulin_core.pack.Vector.Insts.CoreCloneClone
        form
    let entry1 ← alloc.vec.Vec.push entry v
    let v1 ← group.without «to» i
    let targets1 ← alloc.vec.Vec.push targets v1
    let given1 ←
      alloc.vec.Vec.push given (alloc.vec.Vec.new moulin_core.pack.Vector)
    ok (cont (iter1, entry1, targets1, given1))

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::new]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Field.new_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.Usize)
  (form : Slice moulin_core.pack.Vector)
  (entry : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (targets : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.pack.Vector)))
  := do
  loop
    (fun (iter1, entry1, targets1, given1) => wire.Field.new_loop.body «to»
      form iter1 entry1 targets1 given1)
    (iter, entry, targets, given)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::new]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.new
  (group1 : group.Group) (route : wire.Route) («name» : Slice Std.U8)
  («from» : Slice Std.Usize) («to» : Slice Std.Usize)
  (form : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let i ← group.Group.size group1
  let (entry, targets, given) ←
    wire.Field.new_loop { start := 0#usize, «end» := i } «to» form
      (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.pack.Vector))
      (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec.new
      (alloc.vec.Vec moulin_core.pack.Vector))
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 «name»
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize «from»
  ok { route, «name» := v, «from» := v1, entry, «to» := targets, given }

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::plain]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.plain
  (group1 : group.Group) (route : wire.Route) («from» : Slice Std.Usize)
  (form : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  wire.Field.new group1 route s «from» s1 form

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::echo]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.echo
  (group1 : group.Group) («name» : Slice Std.U8)
  (form : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let v ← group.Group.olds group1
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref group1.holders
  wire.Field.new group1 wire.Route.Echo «name» s s1 form

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::rows]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Landed.rows_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : wire.Landed) (n : Std.Usize) (v : Std.Usize)
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        self.fields n
    let i1 ← Slice.index_usize places i
    let form ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) f.entry i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.pack.Vector) form { «end» := v }
    let start ← moulin_core.pack.len s
    let i2 ← Slice.index_usize places i
    let s1 ← wire.Landed.entry self n i2
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) form v
    let i3 ← moulin_core.pack.Vector.len v1
    let i4 ← start + i3
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s1 { start, «end» := i4 }
    let rows1 ← moulin_core.pack.read_into moulin_corefieldScalarInst s2 rows
    ok (cont (iter1, rows1))

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::rows]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Landed.rows_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (self : wire.Landed) (n : Std.Usize)
  (v : Std.Usize) (places : Slice Std.Usize) (rows : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => wire.Landed.rows_loop.body
      moulin_corefieldScalarInst self n v places iter1 rows1)
    (iter, rows)

/-- [moulin_majority::wire::{moulin_majority::wire::Landed}::rows]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Landed.rows
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : wire.Landed) (n : Std.Usize) (v : Std.Usize)
  (places : Slice Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len places
  wire.Landed.rows_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } self n v places (alloc.vec.Vec.new F)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::and]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.Field.and_loop.body
  (places : Slice Std.Usize) (more : Slice moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize) (self : wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Field)
    wire.Field)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize places i
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.pack.Vector)) self.entry i1
    let v1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone v more
    let v2 := index_mut_back v1
    ok (cont (iter1, { self with entry := v2 }))

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::and]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.Field.and_loop
  (iter : core.ops.range.Range Std.Usize) (self : wire.Field)
  (places : Slice Std.Usize) (more : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  loop
    (fun (iter1, self1) => wire.Field.and_loop.body places more iter1 self1)
    (iter, self)

/-- [moulin_majority::wire::{moulin_majority::wire::Field}::and]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.and
  (self : wire.Field) (places : Slice Std.Usize)
  (more : Slice moulin_core.pack.Vector) :
  Result wire.Field
  := do
  let i := Slice.len places
  wire.Field.and_loop { start := 0#usize, «end» := i } self places more

/-- [moulin_majority::wire::{impl core::clone::Clone for moulin_majority::wire::Route}::clone]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Route.Insts.CoreCloneClone.clone
  (self : wire.Route) : Result wire.Route := do
  ok self

/-- [moulin_majority::wire::{impl core::clone::Clone for moulin_majority::wire::Field}::clone]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Field.Insts.CoreCloneClone.clone
  (self : wire.Field) : Result wire.Field := do
  let r ← wire.Route.Insts.CoreCloneClone.clone self.route
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.name
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.from
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      moulin_core.pack.Vector.Insts.CoreCloneClone) self.entry
  let v3 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      core.clone.CloneUsize) self.to
  let v4 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      moulin_core.pack.Vector.Insts.CoreCloneClone) self.given
  ok
    {
      route := r,
      «name» := v,
      «from» := v1,
      entry := v2,
      «to» := v3,
      given := v4
    }

/-- [moulin_majority::wire::list]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.list
  (field : wire.Field) (message : wire.Cut) (n : Std.Usize)
  (common : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.List
  if b
  then
    let i ← 2#usize * n
    let s ← wire.Cut.at message i
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s
  else
    let b1 ←
      wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Echo
    if b1
    then
      let i ← 2#usize * n
      let s ← wire.Cut.at message i
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s
    else ok common

/-- [moulin_majority::wire::hand]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.hand_loop.body
  (r : wire.Route) («to» : alloc.vec.Vec Std.Usize) (entry : Slice Std.U8)
  (tags : Slice Std.U8)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (row : Std.Usize)
  (piece : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some r1 =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» r1
    let b ← wire.Route.Insts.CoreCmpPartialEqRoute.eq r wire.Route.Hand
    if b
    then
      let (v, index_mut_back) ← Slice.index_mut_usize «private» j
      let i ← piece * r1
      let i1 ← r1 + 1#usize
      let i2 ← piece * i1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) entry
          { start := i, «end» := i2 }
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      let s1 := index_mut_back v1
      ok (cont (iter1, s1))
    else
      let (v, index_mut_back) ← Slice.index_mut_usize «private» j
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) rows
      let i ← row * j
      let i1 ← j + 1#usize
      let i2 ← row * i1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := i, «end» := i2 }
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      let private1 := index_mut_back v2
      let (v3, index_mut_back1) ← Slice.index_mut_usize private1 j
      let i3 ← wire.TAG * r1
      let i4 ← r1 + 1#usize
      let i5 ← wire.TAG * i4
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) tags
          { start := i3, «end» := i5 }
      let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s1
      let s2 := index_mut_back1 v4
      ok (cont (iter1, s2))

/-- [moulin_majority::wire::hand]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.hand_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Route)
  («private» : Slice (alloc.vec.Vec Std.U8)) («to» : alloc.vec.Vec Std.Usize)
  (entry : Slice Std.U8) (tags : Slice Std.U8)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (row : Std.Usize)
  (piece : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => wire.hand_loop.body r «to» entry tags rows row
      piece iter1 private1)
    (iter, «private»)

/-- [moulin_majority::wire::hand]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.hand
  (field : wire.Field) (group1 : group.Group) (message : wire.Cut)
  (n : Std.Usize) (i : Std.Usize) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let «to» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) field.to i
  let i1 ← 2#usize * n
  let entry ← wire.Cut.at message i1
  let i2 ← 2#usize * n
  let i3 ← i2 + 1#usize
  let tags ← wire.Cut.at message i3
  let spread ←
    wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Spread
  let rows ←
    if spread
    then wire.Field.spread field group1 entry
    else
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) rows
  let i4 := alloc.vec.Vec.len v
  let i5 := alloc.vec.Vec.len group1.old
  let row ← i4 / i5
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) field.entry 0#usize
  let s := alloc.vec.Vec.deref v1
  let piece ← moulin_core.pack.len s
  let i6 := alloc.vec.Vec.len «to»
  wire.hand_loop { start := 0#usize, «end» := i6 } field.route «private» «to»
    entry tags rows row piece

/-- [moulin_majority::wire::relay]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.relay_loop.body
  (r : wire.Route) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (group1 : group.Group) (messages : Slice wire.Cut) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (common : alloc.vec.Vec Std.U8)
  («private» : Slice (alloc.vec.Vec Std.U8)) (hands : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Slice (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec Std.U8) ×
    (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (common, «private»))
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        s
    let c ← Slice.index_usize messages i
    let common1 ←
      wire.list
        {
          route := r,
          «name» := v,
          «from» := v1,
          entry := v2,
          «to» := v3,
          given := v4
        } c n common
    if hands
    then
      let c1 ← Slice.index_usize messages i
      let private1 ←
        wire.hand
          {
            route := r,
            «name» := v,
            «from» := v1,
            entry := v2,
            «to» := v3,
            given := v4
          } group1 c1 n i «private»
      ok (cont (iter1, common1, private1, true))
    else ok (cont (iter1, common1, «private», false))

/-- [moulin_majority::wire::relay]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.relay_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Route)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (group1 : group.Group) (messages : Slice wire.Cut) (n : Std.Usize)
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8))
  (hands : Bool) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, common1, private1, hands1) => wire.relay_loop.body r v v1 v2
      v3 v4 group1 messages n iter1 common1 private1 hands1)
    (iter, common, «private», hands)

/-- [moulin_majority::wire::relay]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.relay
  (field : wire.Field) (group1 : group.Group) (messages : Slice wire.Cut)
  (n : Std.Usize) (common : alloc.vec.Vec Std.U8)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let b ← wire.Field.tagged field
  let (field1, hands) ←
    if b
    then ok (field, true)
    else
      do
      let hands1 ←
        wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Hand
      ok (field, hands1)
  let i := alloc.vec.Vec.len field1.from
  wire.relay_loop { start := 0#usize, «end» := i } field1.route field1.name
    field1.from field1.entry field1.to field1.given group1 messages n common
    «private» hands

/-- [moulin_majority::wire::add]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.add_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let t ← Slice.index_usize sums k
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) values k
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let s ← Slice.update sums k t2
    ok (cont (iter1, s))

/-- [moulin_majority::wire::add]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.add_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice F)
  (values : alloc.vec.Vec F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, sums1) => wire.add_loop.body moulin_corefieldScalarInst values
      iter1 sums1)
    (iter, sums)

/-- [moulin_majority::wire::add]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.add
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (sums : Slice F) (bytes : Slice Std.U8) :
  Result (Slice F)
  := do
  let values ← moulin_core.pack.read_values moulin_corefieldScalarInst bytes
  let i := Slice.len sums
  wire.add_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i }
    sums values

/-- [moulin_majority::wire::sum]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.sum_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (messages : Slice wire.Cut) («from» : Slice Std.Usize) (n : Std.Usize)
  (start : Std.Usize) (i : Std.Usize) (i1 : Std.U32) (i2 : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i3 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let i4 ← Slice.index_usize «from» i3
    let c ← Slice.index_usize messages i4
    let s1 ← wire.Cut.at c n
    let i5 ←
      moulin_core.pack.Vector.len { count := i, bits := i1, modulus := i2 }
    let i6 ← start + i5
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s1 { start, «end» := i6 }
    let s3 ← wire.add moulin_corefieldScalarInst s s2
    let sums1 := deref_mut_back s3
    ok (cont (iter1, sums1))

/-- [moulin_majority::wire::sum]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.sum_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (messages : Slice wire.Cut)
  («from» : Slice Std.Usize) (n : Std.Usize) (start : Std.Usize)
  (i : Std.Usize) (i1 : Std.U32) (i2 : Std.U64) (sums : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, sums1) => wire.sum_loop.body moulin_corefieldScalarInst
      messages «from» n start i i1 i2 iter1 sums1)
    (iter, sums)

/-- [moulin_majority::wire::sum]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.sum
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (messages : Slice wire.Cut) («from» : Slice Std.Usize) (n : Std.Usize)
  (start : Std.Usize) (vector : moulin_core.pack.Vector) :
  Result (alloc.vec.Vec F)
  := do
  let t ← moulin_corefieldScalarInst.ZERO
  let sums ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t vector.count
  let i := Slice.len «from»
  wire.sum_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i }
    messages «from» n start vector.count vector.bits vector.modulus sums

/-- [moulin_majority::wire::write_sum]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.write_sum_loop.body
  (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (messages : Slice wire.Cut) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (start : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v2 =>
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) v1 0#usize
    let vector ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) v3 v2
    let i ← moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
    let out1 ←
      if vector.modulus = i
      then
        do
        let s := alloc.vec.Vec.deref v
        let i1 ← 2#usize * n
        let v4 ←
          wire.sum moulin_core.field.Fp.Insts.Moulin_coreFieldScalar messages s
            i1 start vector
        let s1 := alloc.vec.Vec.deref v4
        moulin_core.pack.Vector.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar vector out s1
      else
        do
        let s := alloc.vec.Vec.deref v
        let i1 ← 2#usize * n
        let v4 ←
          wire.sum moulin_core.field.Fq.Insts.Moulin_coreFieldScalar messages s
            i1 start vector
        let s1 := alloc.vec.Vec.deref v4
        moulin_core.pack.Vector.write_values
          moulin_core.field.Fq.Insts.Moulin_coreFieldScalar vector out s1
    let i1 ← moulin_core.pack.Vector.len vector
    let start1 ← start + i1
    ok (cont (iter1, out1, start1))

/-- [moulin_majority::wire::write_sum]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.write_sum_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector))
  (messages : Slice wire.Cut) (n : Std.Usize) (out : alloc.vec.Vec Std.U8)
  (start : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, start1) => wire.write_sum_loop.body v v1 messages n
      iter1 out1 start1)
    (iter, out, start)

/-- [moulin_majority::wire::write_sum]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.write_sum
  (field : wire.Field) (messages : Slice wire.Cut) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.pack.Vector)) field.entry 0#usize
  let i := alloc.vec.Vec.len v
  wire.write_sum_loop { start := 0#usize, «end» := i } field.from field.entry
    messages n out 0#usize

/-- [moulin_majority::wire::reply]: loop body 1:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.reply_loop0_loop0.body
  (given : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some j =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) «private» j
    let v1 ← Slice.index_usize given j
    let s := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let private1 := index_mut_back v2
    ok (cont (iter1, private1))

/-- [moulin_majority::wire::reply]: loop 1:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.reply_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (given : Slice (alloc.vec.Vec Std.U8))
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => wire.reply_loop0_loop0.body given iter1 private1)
    (iter, «private»)

/-- [moulin_majority::wire::reply]: loop body 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.wire.reply_loop0.body
  (fields : Slice wire.Field) (group1 : group.Group)
  (messages : Slice wire.Cut) (words : Slice (alloc.vec.Vec Std.U8))
  (given : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (common : alloc.vec.Vec Std.U8)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (word : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
    ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (common, «private»))
  | some n =>
    let field ← Slice.index_usize fields n
    let b ←
      wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Sum
    if b
    then
      let common1 ← wire.write_sum field messages n common
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
      let (common2, s1) ← wire.relay field group1 messages n common1 s
      let private1 := deref_mut_back s1
      ok (cont (iter1, common2, private1, word))
    else
      let b1 ←
        wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Word
      if b1
      then
        let v ← Slice.index_usize words word
        let s := alloc.vec.Vec.deref v
        let common1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s
        let word1 ← word + 1#usize
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
        let (common2, s2) ← wire.relay field group1 messages n common1 s1
        let private1 := deref_mut_back s2
        ok (cont (iter1, common2, private1, word1))
      else
        let b2 ←
          wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Give
        if b2
        then
          let i := Slice.len given
          let private1 ←
            wire.reply_loop0_loop0 { start := 0#usize, «end» := i } given
              «private»
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut private1)
          let (common1, s1) ← wire.relay field group1 messages n common s
          let private2 := deref_mut_back s1
          ok (cont (iter1, common1, private2, word))
        else
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
          let (common1, s1) ← wire.relay field group1 messages n common s
          let private1 := deref_mut_back s1
          ok (cont (iter1, common1, private1, word))

/-- [moulin_majority::wire::reply]: loop 0:
    Source: 'moulin/majority/src/wire.rs' -/
@[rust_loop]
def _root_.moulin_majority.wire.reply_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (group1 : group.Group) (messages : Slice wire.Cut)
  (words : Slice (alloc.vec.Vec Std.U8)) (given : Slice (alloc.vec.Vec Std.U8))
  (common : alloc.vec.Vec Std.U8)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (word : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, common1, private1, word1) => wire.reply_loop0.body fields
      group1 messages words given iter1 common1 private1 word1)
    (iter, common, «private», word)

/-- [moulin_majority::wire::reply]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.reply
  (fields : Slice wire.Field) (group1 : group.Group)
  (messages : Slice wire.Cut) (words : Slice (alloc.vec.Vec Std.U8))
  (given : Slice (alloc.vec.Vec Std.U8)) :
  Result wire.Reply
  := do
  let i ← group.Group.size group1
  let «private» ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i
  let i1 := Slice.len fields
  let (common, private1) ←
    wire.reply_loop0 { start := 0#usize, «end» := i1 } fields group1 messages
      words given (alloc.vec.Vec.new Std.U8) «private» 0#usize
  ok { common, «private» := private1 }

/-- [moulin_majority::wire::{moulin_majority::wire::Reply}::shared]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Reply.shared (self : wire.Reply) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.common
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 := alloc.vec.Vec.deref self.common
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1

/-- [moulin_majority::wire::{impl core::clone::Clone for moulin_majority::wire::Reply}::clone]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Reply.Insts.CoreCloneClone.clone
  (self : wire.Reply) : Result wire.Reply := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.common
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.private
  ok { common := v, «private» := v1 }

/-- Trait implementation: [moulin_majority::wire::{impl core::clone::Clone for moulin_majority::wire::Field}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Field.Insts.CoreCloneClone : core.clone.Clone wire.Field := {
  clone := wire.Field.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::wire::{impl core::default::Default for moulin_majority::wire::Reply}::default]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Reply.Insts.CoreDefaultDefault.default : Result wire.Reply := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U8)
  ok { common := v, «private» := v1 }

/-- [moulin_majority::wire::{moulin_majority::wire::Reply}::to]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Reply.to
  (self : wire.Reply) (j : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  let bytes ← wire.Reply.shared self
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.private j
  let s := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s

/-- Trait implementation: [moulin_majority::wire::{impl core::clone::Clone for moulin_majority::wire::Route}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Route.Insts.CoreCloneClone : core.clone.Clone wire.Route := {
  clone := wire.Route.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::wire::{impl core::marker::Copy for moulin_majority::wire::Route}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Route.Insts.CoreMarkerCopy : core.marker.Copy wire.Route := {
  cloneInst := wire.Route.Insts.CoreCloneClone
}

/-- [moulin_majority::wire::{impl core::fmt::Debug for moulin_majority::wire::Route}::fmt]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Route.Insts.CoreFmtDebug.fmt
  (self : wire.Route) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | wire.Route.List => core.fmt.Formatter.write_str f (Rust.toStr "List")
  | wire.Route.Echo => core.fmt.Formatter.write_str f (Rust.toStr "Echo")
  | wire.Route.Sum => core.fmt.Formatter.write_str f (Rust.toStr "Sum")
  | wire.Route.Hand => core.fmt.Formatter.write_str f (Rust.toStr "Hand")
  | wire.Route.Spread => core.fmt.Formatter.write_str f (Rust.toStr "Spread")
  | wire.Route.Tell => core.fmt.Formatter.write_str f (Rust.toStr "Tell")
  | wire.Route.Word => core.fmt.Formatter.write_str f (Rust.toStr "Word")
  | wire.Route.Give => core.fmt.Formatter.write_str f (Rust.toStr "Give")

/-- Trait implementation: [moulin_majority::wire::{impl core::fmt::Debug for moulin_majority::wire::Route}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Route.Insts.CoreFmtDebug : core.fmt.Debug wire.Route := {
  fmt := wire.Route.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [moulin_majority::wire::{impl core::marker::StructuralPartialEq for moulin_majority::wire::Route}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Route.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq wire.Route := {
}

/-- Trait implementation: [moulin_majority::wire::{impl core::cmp::PartialEq<moulin_majority::wire::Route> for moulin_majority::wire::Route}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
impl_def wire.Route.Insts.CoreCmpPartialEqRoute : core.cmp.PartialEq wire.Route
  wire.Route := {
  eq := wire.Route.Insts.CoreCmpPartialEqRoute.eq
  ne := core.cmp.PartialEq.ne.trait_default
    wire.Route.Insts.CoreCmpPartialEqRoute
}

/-- [moulin_majority::wire::{impl core::cmp::Eq for moulin_majority::wire::Route}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/wire.rs' -/
def _root_.moulin_majority.wire.Route.Insts.CoreCmpEq.assert_fields_are_eq
  (self : wire.Route) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::wire::{impl core::cmp::Eq for moulin_majority::wire::Route}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Route.Insts.CoreCmpEq : core.cmp.Eq wire.Route := {
  partialEqInst := wire.Route.Insts.CoreCmpPartialEqRoute
  assert_fields_are_eq := wire.Route.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_majority::wire::{impl core::clone::Clone for moulin_majority::wire::Reply}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Reply.Insts.CoreCloneClone : core.clone.Clone wire.Reply := {
  clone := wire.Reply.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::wire::{impl core::default::Default for moulin_majority::wire::Reply}]
    Source: 'moulin/majority/src/wire.rs' -/
@[reducible]
def _root_.moulin_majority.wire.Reply.Insts.CoreDefaultDefault : core.default.Default wire.Reply := {
  default := wire.Reply.Insts.CoreDefaultDefault.default
}

end moulin_majority
