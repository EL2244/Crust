-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
import Rust.GyreHelped.Funs.Extension
import Rust.GyreHelped.Funs.Field
import Rust.GyreHelped.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::key::N1]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.N1 : Std.Usize := 1280#usize

/-- [gyre_helped::key::N2]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.N2 : Std.Usize := 1536#usize

/-- [gyre_helped::key::E_VALUES]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.E_VALUES : Std.Usize := 308#usize

/-- [gyre_helped::key::SET]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.key.SET : mldsa.params.Set := mldsa.params.Set.MlDsa65

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.Public.ct_loop.body
  (self : key.Public) (c_hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize self.t_hat i
    let p ← mldsa.ring.product c_hat a
    let p1 ← mldsa.ring.intt p
    let s ← lift (Array.to_slice p1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.Public.ct_loop
  (iter : core.ops.range.Range Std.Usize) (self : key.Public)
  (c_hat : Array Std.U32 256#usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => key.Public.ct_loop.body self c_hat iter1 out1)
    (iter, out)

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.ct
  (self : key.Public) (c_hat : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 key.N2
  key.Public.ct_loop { start := 0#usize, «end» := 6#usize } self c_hat out

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct0]: loop body 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.Public.ct0_loop0_loop0.body
  (p : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize p j
    let i1 ← mldsa.ring.centre i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct0]: loop 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.Public.ct0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I32)
  (p : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, out1) => key.Public.ct0_loop0_loop0.body p iter1 out1)
    (iter, out)

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct0]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.Public.ct0_loop0.body
  (self : key.Public) (c_hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize self.t0_hat i
    let p ← mldsa.ring.product c_hat a
    let p1 ← mldsa.ring.intt p
    let out1 ←
      key.Public.ct0_loop0_loop0 { start := 0#usize, «end» := 256#usize } out
        p1
    ok (cont (iter1, out1))

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct0]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.Public.ct0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : key.Public)
  (c_hat : Array Std.U32 256#usize) (out : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, out1) => key.Public.ct0_loop0.body self c_hat iter1 out1)
    (iter, out)

/-- [gyre_helped::key::{gyre_helped::key::Public}::ct0]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.ct0
  (self : key.Public) (c_hat : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.I32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I32 key.N2
  key.Public.ct0_loop0 { start := 0#usize, «end» := 6#usize } self c_hat out

/-- [gyre_helped::key::M_VALUES]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.M_VALUES : Std.Usize := 640#usize

/-- [gyre_helped::key::OUTPUTS]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.key.OUTPUTS : Result Std.Usize := do
  let i ← key.N1 + key.N2
  let i1 ← i + key.E_VALUES
  i1 + key.M_VALUES

/-- [gyre_helped::key::MOST]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.MOST : Std.Usize := 1024#usize

/-- [gyre_helped::key::{gyre_helped::key::Public}::degree]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.degree (self : key.Public) : Result Std.Usize := do
  let i ← self.corrupt + self.lanes
  i - 1#usize

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}::drop]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop.drop_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (extension.Ext 11#usize))) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}::drop]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop.drop_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, v1) => key.HelperKey.Insts.CoreOpsDropDrop.drop_loop0.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}::drop]: loop body 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop.drop_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let a1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}::drop]: loop 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop.drop_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v1) => key.HelperKey.Insts.CoreOpsDropDrop.drop_loop1.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}::drop]: loop body 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop.drop_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let a1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}::drop]: loop 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop.drop_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v1) => key.HelperKey.Insts.CoreOpsDropDrop.drop_loop2.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}::drop]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop.drop
  (self : key.HelperKey) : Result key.HelperKey := do
  let i := alloc.vec.Vec.len self.k
  let v ←
    key.HelperKey.Insts.CoreOpsDropDrop.drop_loop0
      { start := 0#usize, «end» := i } self.k
  let i1 := alloc.vec.Vec.len self.holders
  let v1 ←
    key.HelperKey.Insts.CoreOpsDropDrop.drop_loop1
      { start := 0#usize, «end» := i1 } self.holders
  let i2 := alloc.vec.Vec.len self.peers
  let v2 ←
    key.HelperKey.Insts.CoreOpsDropDrop.drop_loop2
      { start := 0#usize, «end» := i2 } self.peers
  ok { self with k := v, holders := v1, peers := v2 }

/-- [gyre_helped::key::{gyre_helped::key::Public}::shape]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.shape
  (self : key.Public) : Result (Array Std.Usize 6#usize) := do
  ok
    (Array.make 6#usize [
      self.holders, self.threshold, self.helpers, self.corrupt, self.lanes,
      self.level
      ])

/-- [gyre_helped::key::{gyre_helped::key::Pin}::matches]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Pin.matches
  (self : key.Pin) («public» : key.Public) : Result Bool := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.rho ()
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) «public».rho ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
        self.t ()
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
        «public».t ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 s2 s3
    if b1
    then
      let a ← key.Public.shape «public»
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize self.shape
        a
    else ok false
  else ok false

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::serves]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.serves
  (self : key.HelperKey) («public» : key.Public) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kid
      «public».kid
  if b
  then key.Pin.matches self.pin «public»
  else ok false

/-- [gyre_helped::key::inner]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.inner_loop.body
  (k : Slice (extension.Ext 11#usize)) (v : Slice (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : extension.Ext 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    11#usize)) (extension.Ext 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let e ← Slice.index_usize k p
    let e1 ← Slice.index_usize v p
    let sum1 ← extension.Ext.plus_product sum e e1
    ok (cont (iter1, sum1))

/-- [gyre_helped::key::inner]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.inner_loop
  (iter : core.ops.range.Range Std.Usize) (k : Slice (extension.Ext 11#usize))
  (v : Slice (extension.Ext 11#usize)) (sum : extension.Ext 11#usize) :
  Result (extension.Ext 11#usize)
  := do
  loop
    (fun (iter1, sum1) => key.inner_loop.body k v iter1 sum1)
    (iter, sum)

/-- [gyre_helped::key::inner]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.inner
  (k : Slice (extension.Ext 11#usize)) (v : Slice (extension.Ext 11#usize)) :
  Result (extension.Ext 11#usize)
  := do
  let n := Slice.len k
  let i := Slice.len v
  let n1 ← if i < n
           then ok (Slice.len v)
           else ok n
  key.inner_loop { start := 0#usize, «end» := n1 } k v
    (extension.Ext.ZERO 11#usize)

/-- [gyre_helped::key::poly_of]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.poly_of_loop.body
  (v : Slice Std.U32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← i1 + j
    let i3 ← Slice.index_usize v i2
    let a ← Array.update out j i3
    ok (cont (iter1, a))

/-- [gyre_helped::key::poly_of]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.poly_of_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (i : Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => key.poly_of_loop.body v i iter1 out1)
    (iter, out)

/-- [gyre_helped::key::poly_of]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.poly_of
  (v : Slice Std.U32) (i : Std.Usize) : Result (Array Std.U32 256#usize) := do
  let out := Array.repeat 256#usize 0#u32
  key.poly_of_loop { start := 0#usize, «end» := 256#usize } v i out

/-- [gyre_helped::key::V_E]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.V_E : Std.Usize := 28#usize

/-- [gyre_helped::key::V_LEN]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.V_LEN : Std.Usize := 284#usize

/-- [gyre_helped::key::vector]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.vector_loop0.body
  (e : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 11#usize * i
    let e1 ← extension.Ext.at 11#usize e i1
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [gyre_helped::key::vector]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.vector_loop0
  (iter : core.ops.range.Range Std.Usize) (e : Slice Std.U32)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, out1) => key.vector_loop0.body e iter1 out1)
    (iter, out)

/-- [gyre_helped::key::vector]: loop body 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.vector_loop1.body
  (first : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 11#usize)) (Array (Array Std.U32 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some i =>
    let a ← key.poly_of first i
    let hat1 ← Array.update hat i a
    let (a1, index_mut_back) ← Array.index_mut_usize hat1 i
    let a2 ← mldsa.ring.ntt a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [gyre_helped::key::vector]: loop 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.vector_loop1
  (iter : core.ops.range.Range Std.Usize) (first : Slice Std.U32)
  (hat : Array (Array Std.U32 256#usize) 11#usize) :
  Result (Array (Array Std.U32 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, hat1) => key.vector_loop1.body first iter1 hat1)
    (iter, hat)

/-- [gyre_helped::key::vector]: loop body 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.vector_loop2.body
  (second : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 11#usize)) (Array (Array Std.U32 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some i =>
    let a ← key.poly_of second i
    let i1 ← 5#usize + i
    let hat1 ← Array.update hat i1 a
    let i2 ← 5#usize + i
    let (a1, index_mut_back) ← Array.index_mut_usize hat1 i2
    let a2 ← mldsa.ring.ntt a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [gyre_helped::key::vector]: loop 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.vector_loop2
  (iter : core.ops.range.Range Std.Usize) (second : Slice Std.U32)
  (hat : Array (Array Std.U32 256#usize) 11#usize) :
  Result (Array (Array Std.U32 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, hat1) => key.vector_loop2.body second iter1 hat1)
    (iter, hat)

/-- [gyre_helped::key::vector]: loop body 4:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.vector_loop3_loop0.body
  (hat : Array (Array Std.U32 256#usize) 11#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slot : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slot)
  | some i =>
    let a ← Array.index_usize hat i
    let i1 ← Array.index_usize a p
    let a1 ← Array.update slot i i1
    ok (cont (iter1, a1))

/-- [gyre_helped::key::vector]: loop 4:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.vector_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 11#usize) (p : Std.Usize)
  (slot : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, slot1) => key.vector_loop3_loop0.body hat p iter1 slot1)
    (iter, slot)

/-- [gyre_helped::key::vector]: loop body 3:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.vector_loop3.body
  (hat : Array (Array Std.U32 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let slot := Array.repeat 11#usize 0#u32
    let slot1 ←
      key.vector_loop3_loop0 { start := 0#usize, «end» := 11#usize } hat p slot
    let out1 ← alloc.vec.Vec.push out slot1
    ok (cont (iter1, out1))

/-- [gyre_helped::key::vector]: loop 3:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.vector_loop3
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize))
  (hat : Array (Array Std.U32 256#usize) 11#usize) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, out1) => key.vector_loop3.body hat iter1 out1)
    (iter, out)

/-- [gyre_helped::key::vector]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.vector
  (e : Slice Std.U32) (first : Slice Std.U32) (second : Slice Std.U32) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (extension.Ext 11#usize) key.V_LEN
  let out1 ← key.vector_loop0 { start := 0#usize, «end» := key.V_E } e out
  let a := Array.repeat 256#usize 0#u32
  let hat := Array.repeat 11#usize a
  let hat1 ← key.vector_loop1 { start := 0#usize, «end» := 5#usize } first hat
  let hat2 ←
    key.vector_loop2 { start := 0#usize, «end» := 6#usize } second hat1
  let out2 ←
    key.vector_loop3 { start := 0#usize, «end» := 256#usize } out1 hat2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) hat2
  ok out2

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::serves]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.serves
  (self : key.HolderKey) («public» : key.Public) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kid
      «public».kid
  if b
  then key.Pin.matches self.pin «public»
  else ok false

/-- [gyre_helped::key::MOST_HELPERS]
    Source: 'gyre-helped/src/key.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.key.MOST_HELPERS : Std.Usize := 128#usize

/-- [gyre_helped::key::below_q]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.below_q_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Slice.index_usize v i
    ok (cont (iter1, ok1 && (i1 < mldsa.ring.Q)))

/-- [gyre_helped::key::below_q]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.below_q_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => key.below_q_loop.body v iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::key::below_q]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.below_q (v : Slice Std.U32) : Result Bool := do
  let i := Slice.len v
  key.below_q_loop { start := 0#usize, «end» := i } v true

/-- [gyre_helped::key::{gyre_helped::key::Public}::new]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.Public.new_loop.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (t1 : Array (Array Std.U32 256#usize) 6#usize)
  (t_hat : Array (Array Std.U32 256#usize) 6#usize)
  (t0_hat : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × (Array (Array Std.U32 256#usize) 6#usize) × (Array
    (Array Std.U32 256#usize) 6#usize)) ((Array (Array Std.U32 256#usize)
    6#usize) × (Array (Array Std.U32 256#usize) 6#usize) × (Array (Array
    Std.U32 256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t_hat, t0_hat))
  | some i =>
    let whole ← key.poly_of t i
    let (high, low) ← mldsa.round.power2rounds whole
    let a ← Array.update t1 i high
    let a1 ← mldsa.ring.lifted low
    let t0_hat1 ← Array.update t0_hat i a1
    let (a2, index_mut_back) ← Array.index_mut_usize t0_hat1 i
    let a3 ← mldsa.ring.ntt a2
    let t_hat1 ← Array.update t_hat i whole
    let (a4, index_mut_back1) ← Array.index_mut_usize t_hat1 i
    let a5 ← mldsa.ring.ntt a4
    let a6 := index_mut_back a3
    let a7 := index_mut_back1 a5
    ok (cont (iter1, a, a7, a6))

/-- [gyre_helped::key::{gyre_helped::key::Public}::new]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.Public.new_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (t1 : Array (Array Std.U32 256#usize) 6#usize)
  (t_hat : Array (Array Std.U32 256#usize) 6#usize)
  (t0_hat : Array (Array Std.U32 256#usize) 6#usize) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × (Array (Array Std.U32
    256#usize) 6#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, t11, t_hat1, t0_hat1) => key.Public.new_loop.body t iter1 t11
      t_hat1 t0_hat1)
    (iter, t1, t_hat, t0_hat)

/-- [gyre_helped::key::{gyre_helped::key::Public}::new]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.new
  (rho : Array Std.U8 32#usize) (t : Slice Std.U32)
  (kid : Array Std.U8 64#usize) (shape : Array Std.Usize 6#usize) :
  Result (Option key.Public)
  := do
  let holders ← Array.index_usize shape 0#usize
  let threshold ← Array.index_usize shape 1#usize
  let helpers ← Array.index_usize shape 2#usize
  let corrupt ← Array.index_usize shape 3#usize
  let lanes ← Array.index_usize shape 4#usize
  let level ← Array.index_usize shape 5#usize
  let i := Slice.len t
  if i != key.N2
  then ok none
  else
    let b ← key.below_q t
    if b
    then
      if threshold = 0#usize
      then ok none
      else
        if threshold > holders
        then ok none
        else
          if holders > key.MOST
          then ok none
          else
            if helpers > key.MOST_HELPERS
            then ok none
            else
              if level > key.MOST
              then ok none
              else
                if corrupt > key.MOST
                then ok none
                else
                  if lanes > key.MOST
                  then ok none
                  else
                    if lanes = 0#usize
                    then ok none
                    else
                      let i1 ← corrupt + 1#usize
                      if lanes > i1
                      then ok none
                      else
                        if level < lanes
                        then ok none
                        else
                          let i2 ← 2#usize * corrupt
                          let i3 ← i2 + lanes
                          let i4 ← i3 + level
                          let i5 ← i4 - 2#usize
                          if i5 >= helpers
                          then ok none
                          else
                            let a := Array.repeat 256#usize 0#u32
                            let t1 := Array.repeat 6#usize a
                            let a1 := Array.repeat 256#usize 0#u32
                            let t_hat := Array.repeat 6#usize a1
                            let a2 := Array.repeat 256#usize 0#u32
                            let t0_hat := Array.repeat 6#usize a2
                            let (t11, t_hat1, t0_hat1) ←
                              key.Public.new_loop
                                { start := 0#usize, «end» := 6#usize } t t1
                                t_hat t0_hat
                            let i6 ← mldsa.params.Set.pk_len key.SET
                            let pk ←
                              alloc.vec.from_elem core.clone.CloneU8 0#u8 i6
                            let s ← lift (Array.to_slice t11)
                            let (s1, deref_mut_back) ←
                              lift (alloc.vec.Vec.deref_mut pk)
                            let s2 ← mldsa.encode.pk_encode key.SET rho s s1
                            let pk1 := deref_mut_back s2
                            let s3 := alloc.vec.Vec.deref pk1
                            let o ← mldsa.verify.PublicKey.expand key.SET s3
                            let cf ←
                              core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                o
                            match cf with
                            | core.ops.control_flow.ControlFlow.Continue val =>
                              let v ←
                                alloc.slice.Slice.to_vec core.clone.CloneU32 t
                              ok (some
                                {
                                  rho,
                                  t := v,
                                  t1 := t11,
                                  pk := pk1,
                                  stock := val,
                                  kid,
                                  holders,
                                  threshold,
                                  helpers,
                                  corrupt,
                                  lanes,
                                  level,
                                  t_hat := t_hat1,
                                  t0_hat := t0_hat1
                                })
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                key.Public residual
    else ok none

/-- [gyre_helped::key::{gyre_helped::key::Public}::rho]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.rho
  (self : key.Public) : Result (Array Std.U8 32#usize) := do
  ok self.rho

/-- [gyre_helped::key::{gyre_helped::key::Public}::t]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.t (self : key.Public) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.t)

/-- [gyre_helped::key::{gyre_helped::key::Public}::t1]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.t1
  (self : key.Public) : Result (Array (Array Std.U32 256#usize) 6#usize) := do
  ok self.t1

/-- [gyre_helped::key::{gyre_helped::key::Public}::pk]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.pk
  (self : key.Public) : Result (alloc.vec.Vec Std.U8) := do
  ok self.pk

/-- [gyre_helped::key::{gyre_helped::key::Public}::stock]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.stock
  (self : key.Public) : Result mldsa.verify.PublicKey := do
  ok self.stock

/-- [gyre_helped::key::{gyre_helped::key::Public}::kid]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.kid
  (self : key.Public) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [gyre_helped::key::{gyre_helped::key::Public}::holders]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.holders (self : key.Public) : Result Std.Usize := do
  ok self.holders

/-- [gyre_helped::key::{gyre_helped::key::Public}::threshold]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.threshold (self : key.Public) : Result Std.Usize := do
  ok self.threshold

/-- [gyre_helped::key::{gyre_helped::key::Public}::helpers]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.helpers (self : key.Public) : Result Std.Usize := do
  ok self.helpers

/-- [gyre_helped::key::{gyre_helped::key::Public}::corrupt]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.corrupt (self : key.Public) : Result Std.Usize := do
  ok self.corrupt

/-- [gyre_helped::key::{gyre_helped::key::Public}::lanes]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.lanes (self : key.Public) : Result Std.Usize := do
  ok self.lanes

/-- [gyre_helped::key::{gyre_helped::key::Public}::level]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.impl.level (self : key.Public) : Result Std.Usize := do
  ok self.level

/-- [gyre_helped::key::{gyre_helped::key::Public}::mu]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.mu
  (self : key.Public) (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  mldsa.hash.mu self.stock.tr context message

/-- [gyre_helped::key::{gyre_helped::key::Public}::public_part]: loop body 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.Public.public_part_loop0_loop0.body
  (self : key.Public) (c_hat : Array Std.U32 256#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slot : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (key.Public × (Array Std.U32 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, slot))
  | some r =>
    let i ← Array.index_usize c_hat p
    let a ← Array.index_usize self.t_hat r
    let i1 ← Array.index_usize a p
    let i2 ← mldsa.ring.mul i i1
    let i3 ← mldsa.ring.mul 16#u32 i2
    let i4 ← field.neg i3
    let i5 ← 5#usize + r
    let a1 ← Array.update slot i5 i4
    ok (cont (iter1, a1))

/-- [gyre_helped::key::{gyre_helped::key::Public}::public_part]: loop 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.Public.public_part_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : key.Public)
  (c_hat : Array Std.U32 256#usize) (p : Std.Usize)
  (slot : Array Std.U32 11#usize) :
  Result (key.Public × (Array Std.U32 11#usize))
  := do
  loop
    (fun (iter1, slot1) => key.Public.public_part_loop0_loop0.body self c_hat p
      iter1 slot1)
    (iter, slot)

/-- [gyre_helped::key::{gyre_helped::key::Public}::public_part]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.Public.public_part_loop0.body
  (c_hat : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (self : key.Public) (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × key.Public ×
    (alloc.vec.Vec (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext
    11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let slot := Array.repeat 11#usize 0#u32
    let (self1, slot1) ←
      key.Public.public_part_loop0_loop0 { start := 0#usize, «end» := 6#usize }
        self c_hat p slot
    let i ← key.V_E + p
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (extension.Ext 11#usize)) out i
    let out1 := index_mut_back slot1
    ok (cont (iter1, self1, out1))

/-- [gyre_helped::key::{gyre_helped::key::Public}::public_part]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.Public.public_part_loop0
  (iter : core.ops.range.Range Std.Usize) (self : key.Public)
  (c_hat : Array Std.U32 256#usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, self1, out1) => key.Public.public_part_loop0.body c_hat iter1
      self1 out1)
    (iter, self, out)

/-- [gyre_helped::key::{gyre_helped::key::Public}::public_part]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Public.public_part
  (self : key.Public) (c_hat : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  let out ←
    alloc.vec.from_elem (extension.Ext.Insts.CoreCloneClone 11#usize)
      (extension.Ext.ZERO 11#usize) key.V_LEN
  key.Public.public_part_loop0 { start := 0#usize, «end» := 256#usize } self
    c_hat out

/-- [gyre_helped::key::sigma]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.sigma_loop0.body
  (s1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some i =>
    let a ← key.poly_of s1 i
    let hat1 ← Array.update hat i a
    let (a1, index_mut_back) ← Array.index_mut_usize hat1 i
    let a2 ← mldsa.ring.ntt a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [gyre_helped::key::sigma]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.sigma_loop0
  (iter : core.ops.range.Range Std.Usize) (s1 : Slice Std.U32)
  (hat : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, hat1) => key.sigma_loop0.body s1 iter1 hat1)
    (iter, hat)

/-- [gyre_helped::key::sigma]: loop body 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.sigma_loop1_loop0.body
  (hat : Array (Array Std.U32 256#usize) 5#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slot : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slot)
  | some i =>
    let a ← Array.index_usize hat i
    let i1 ← Array.index_usize a p
    let i2 ← mldsa.ring.mul 8#u32 i1
    let a1 ← Array.update slot i i2
    ok (cont (iter1, a1))

/-- [gyre_helped::key::sigma]: loop 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.sigma_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 5#usize) (p : Std.Usize)
  (slot : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, slot1) => key.sigma_loop1_loop0.body hat p iter1 slot1)
    (iter, slot)

/-- [gyre_helped::key::sigma]: loop body 3:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.sigma_loop1_loop1.body
  (a_s : Array (Array Std.U32 256#usize) 6#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slot : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slot)
  | some r =>
    let a ← Array.index_usize a_s r
    let i ← Array.index_usize a p
    let i1 ← mldsa.ring.mul 16#u32 i
    let i2 ← 5#usize + r
    let a1 ← Array.update slot i2 i1
    ok (cont (iter1, a1))

/-- [gyre_helped::key::sigma]: loop 3:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.sigma_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a_s : Array (Array Std.U32 256#usize) 6#usize) (p : Std.Usize)
  (slot : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, slot1) => key.sigma_loop1_loop1.body a_s p iter1 slot1)
    (iter, slot)

/-- [gyre_helped::key::sigma]: loop body 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.sigma_loop1.body
  (hat : Array (Array Std.U32 256#usize) 5#usize)
  (a_s : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let slot := Array.repeat 11#usize 0#u32
    let slot1 ←
      key.sigma_loop1_loop0 { start := 0#usize, «end» := 5#usize } hat p slot
    let slot2 ←
      key.sigma_loop1_loop1 { start := 0#usize, «end» := 6#usize } a_s p slot1
    let out1 ← alloc.vec.Vec.push out slot2
    ok (cont (iter1, out1))

/-- [gyre_helped::key::sigma]: loop 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.sigma_loop1
  (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 5#usize)
  (a_s : Array (Array Std.U32 256#usize) 6#usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, out1) => key.sigma_loop1.body hat a_s iter1 out1)
    (iter, out)

/-- [gyre_helped::key::sigma]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.sigma
  («public» : key.Public) (s1 : Slice Std.U32) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let hat := Array.repeat 5#usize a
  let hat1 ← key.sigma_loop0 { start := 0#usize, «end» := 5#usize } s1 hat
  let a1 := Array.repeat 256#usize 0#u32
  let a_s := Array.repeat 6#usize a1
  let s ← lift (Array.to_slice hat1)
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a_s)
  let s3 ← mldsa.ring.Matrix.times_ntt «public».stock.a s s2
  let out := alloc.vec.Vec.with_capacity (extension.Ext 11#usize) 256#usize
  let a_s1 := to_slice_mut_back s3
  let out1 ←
    key.sigma_loop1 { start := 0#usize, «end» := 256#usize } hat1 a_s1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) hat1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a_s1
  ok out1

/-- [gyre_helped::key::against]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.against_loop.body
  (sigma : Slice (extension.Ext 11#usize)) (c_hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : extension.Ext 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext
    11#usize)) (extension.Ext 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let e ← Slice.index_usize sigma p
    let i ← Array.index_usize c_hat p
    let sum1 ← extension.Ext.plus_scaled sum e i
    ok (cont (iter1, sum1))

/-- [gyre_helped::key::against]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.against_loop
  (iter : core.ops.range.Range Std.Usize)
  (sigma : Slice (extension.Ext 11#usize)) (c_hat : Array Std.U32 256#usize)
  (sum : extension.Ext 11#usize) :
  Result (extension.Ext 11#usize)
  := do
  loop
    (fun (iter1, sum1) => key.against_loop.body sigma c_hat iter1 sum1)
    (iter, sum)

/-- [gyre_helped::key::against]:
    Source: 'gyre-helped/src/key.rs' -/
@[reducible]
def _root_.gyre_helped.key.against
  (sigma : Slice (extension.Ext 11#usize)) (c_hat : Array Std.U32 256#usize) :
  Result (extension.Ext 11#usize)
  := do
  key.against_loop { start := 0#usize, «end» := 256#usize } sigma c_hat
    (extension.Ext.ZERO 11#usize)

/-- [gyre_helped::key::elements_fit]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.elements_fit_loop.body
  (v : Slice (extension.Ext 11#usize)) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some p =>
    let e ← Slice.index_usize v p
    let s ← lift (Array.to_slice e)
    let b ← key.below_q s
    ok (cont (iter1, ok1 && b))

/-- [gyre_helped::key::elements_fit]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.elements_fit_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (extension.Ext 11#usize))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => key.elements_fit_loop.body v iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::key::elements_fit]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.elements_fit
  (v : Slice (extension.Ext 11#usize)) (n : Std.Usize) : Result Bool := do
  let i := Slice.len v
  let i1 := Slice.len v
  key.elements_fit_loop { start := 0#usize, «end» := i1 } v (i = n)

/-- [gyre_helped::key::{gyre_helped::key::Pin}::of]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Pin.of («public» : key.Public) : Result key.Pin := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 «public».t
  let a ← key.Public.shape «public»
  ok { rho := «public».rho, t := v, shape := a }

/-- [gyre_helped::key::{gyre_helped::key::Pin}::copy]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.Pin.copy (self : key.Pin) : Result key.Pin := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.t
  ok { self with t := v }

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}::drop]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop.drop_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (extension.Ext 11#usize))) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}::drop]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop.drop_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, v1) => key.HolderKey.Insts.CoreOpsDropDrop.drop_loop0.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}::drop]: loop body 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop.drop_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let a1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}::drop]: loop 1:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop.drop_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v1) => key.HolderKey.Insts.CoreOpsDropDrop.drop_loop1.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}::drop]: loop body 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop.drop_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i
    let a1 ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) a
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}::drop]: loop 2:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop.drop_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v1) => key.HolderKey.Insts.CoreOpsDropDrop.drop_loop2.body
      iter1 v1)
    (iter, v)

/-- [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}::drop]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop.drop
  (self : key.HolderKey) : Result key.HolderKey := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.s1
  let i := alloc.vec.Vec.len self.sigma
  let v1 ←
    key.HolderKey.Insts.CoreOpsDropDrop.drop_loop0
      { start := 0#usize, «end» := i } self.sigma
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) self.k
  let i1 := alloc.vec.Vec.len self.holders
  let v3 ←
    key.HolderKey.Insts.CoreOpsDropDrop.drop_loop1
      { start := 0#usize, «end» := i1 } self.holders
  let i2 := alloc.vec.Vec.len self.helpers
  let v4 ←
    key.HolderKey.Insts.CoreOpsDropDrop.drop_loop2
      { start := 0#usize, «end» := i2 } self.helpers
  ok { self with s1 := v, sigma := v1, k := v2, holders := v3, helpers := v4 }

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::new]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HolderKey.new_loop.body
  (sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (iter : core.ops.range.Range Std.Usize) (values : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (extension.Ext 11#usize))) sigma i
    let s := alloc.vec.Vec.deref v
    let b ← key.elements_fit s 256#usize
    ok (cont (iter1, values && b))

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::new]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HolderKey.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (values : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, values1) => key.HolderKey.new_loop.body sigma iter1 values1)
    (iter, values)

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::new]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.new
  («public» : key.Public) (me : Std.Usize) (s1 : alloc.vec.Vec Std.U32)
  (sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (k : alloc.vec.Vec (extension.Ext 11#usize))
  (holders : alloc.vec.Vec (Array Std.U8 32#usize))
  (helpers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (Option key.HolderKey)
  := do
  let lengths : Bool ←
    if me < «public».holders
    then
      let i := alloc.vec.Vec.len s1
      if i = key.N1
      then let i1 := alloc.vec.Vec.len sigma
           ok (i1 = «public».holders)
      else ok false
    else ok false
  let lengths1 : Bool ←
    if lengths
    then
      let i := alloc.vec.Vec.len holders
      if i = «public».holders
      then let i1 := alloc.vec.Vec.len helpers
           ok (i1 = «public».helpers)
      else ok false
    else ok false
  let s := alloc.vec.Vec.deref s1
  let b ← key.below_q s
  let s2 := alloc.vec.Vec.deref k
  let b1 ← key.elements_fit s2 key.V_LEN
  let i := alloc.vec.Vec.len sigma
  let values ←
    key.HolderKey.new_loop { start := 0#usize, «end» := i } sigma (b && b1)
  let p ← key.Pin.of «public»
  if lengths1
  then
    let b2 ← ct.open core.core.marker.CopyBool values
    if b2
    then
      ok (some
        { me, kid := «public».kid, s1, sigma, k, holders, helpers, pin := p })
    else ok none
  else ok none

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::me]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.impl.me (self : key.HolderKey) : Result Std.Usize := do
  ok self.me

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::s1]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.impl.s1 (self : key.HolderKey) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.s1)

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::sigma]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.impl.sigma
  (self : key.HolderKey) :
  Result (Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  ok (alloc.vec.Vec.deref self.sigma)

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::k]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.impl.k
  (self : key.HolderKey) : Result (Slice (extension.Ext 11#usize)) := do
  ok (alloc.vec.Vec.deref self.k)

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::holders]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.impl.holders
  (self : key.HolderKey) : Result (Slice (Array Std.U8 32#usize)) := do
  ok (alloc.vec.Vec.deref self.holders)

/-- [gyre_helped::key::{gyre_helped::key::HolderKey}::helpers]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HolderKey.impl.helpers
  (self : key.HolderKey) : Result (Slice (Array Std.U8 32#usize)) := do
  ok (alloc.vec.Vec.deref self.helpers)

/-- Trait implementation: [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HolderKey}]
    Source: 'gyre-helped/src/key.rs' -/
@[reducible]
def _root_.gyre_helped.key.HolderKey.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.HolderKey := {
  drop := key.HolderKey.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::new]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HelperKey.new_loop.body
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (iter : core.ops.range.Range Std.Usize) (values : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (extension.Ext 11#usize))) k i
    let s := alloc.vec.Vec.deref v
    let b ← key.elements_fit s key.V_LEN
    ok (cont (iter1, values && b))

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::new]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HelperKey.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) (values : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, values1) => key.HelperKey.new_loop.body k iter1 values1)
    (iter, values)

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::new]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.new
  («public» : key.Public) (me : Std.Usize)
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (holders : alloc.vec.Vec (Array Std.U8 32#usize))
  (peers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (Option key.HelperKey)
  := do
  let lengths : Bool ←
    if me < «public».helpers
    then
      let i := alloc.vec.Vec.len k
      if i = «public».holders
      then let i1 := alloc.vec.Vec.len holders
           ok (i1 = «public».holders)
      else ok false
    else ok false
  let lengths1 : Bool ←
    if lengths
    then let i := alloc.vec.Vec.len peers
         ok (i = «public».helpers)
    else ok false
  let i := alloc.vec.Vec.len k
  let values ← key.HelperKey.new_loop { start := 0#usize, «end» := i } k true
  let p ← key.Pin.of «public»
  if lengths1
  then
    let b ← ct.open core.core.marker.CopyBool values
    if b
    then ok (some { me, kid := «public».kid, k, holders, peers, pin := p })
    else ok none
  else ok none

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::peers]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.impl.peers
  (self : key.HelperKey) : Result (Slice (Array Std.U8 32#usize)) := do
  ok (alloc.vec.Vec.deref self.peers)

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::copy]: loop body 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.key.HelperKey.copy_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (extension.Ext 11#usize))) v i
    let v2 ←
      alloc.vec.CloneVec.clone (extension.Ext.Insts.CoreCloneClone 11#usize) v1
    let k1 ← alloc.vec.Vec.push k v2
    ok (cont (iter1, k1))

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::copy]: loop 0:
    Source: 'gyre-helped/src/key.rs' -/
@[rust_loop]
def _root_.gyre_helped.key.HelperKey.copy_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, k1) => key.HelperKey.copy_loop.body v iter1 k1)
    (iter, k)

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::copy]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.copy (self : key.HelperKey) : Result key.HelperKey := do
  let i := alloc.vec.Vec.len self.k
  let k :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (extension.Ext 11#usize)) i
  let i1 := alloc.vec.Vec.len self.k
  let k1 ← key.HelperKey.copy_loop { start := 0#usize, «end» := i1 } self.k k
  let holders ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.holders
  let peers ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.peers
  let p ← key.Pin.copy self.pin
  ok { self with k := k1, holders, peers, pin := p }

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::me]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.impl.me (self : key.HelperKey) : Result Std.Usize := do
  ok self.me

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::k]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.impl.k
  (self : key.HelperKey) :
  Result (Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  ok (alloc.vec.Vec.deref self.k)

/-- [gyre_helped::key::{gyre_helped::key::HelperKey}::holders]:
    Source: 'gyre-helped/src/key.rs' -/
def _root_.gyre_helped.key.HelperKey.impl.holders
  (self : key.HelperKey) : Result (Slice (Array Std.U8 32#usize)) := do
  ok (alloc.vec.Vec.deref self.holders)

/-- Trait implementation: [gyre_helped::key::{impl core::ops::drop::Drop for gyre_helped::key::HelperKey}]
    Source: 'gyre-helped/src/key.rs' -/
@[reducible]
def _root_.gyre_helped.key.HelperKey.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.HelperKey := {
  drop := key.HelperKey.Insts.CoreOpsDropDrop.drop
}

end gyre_helped
