-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinMajority.Funs.ChannelSame
import Rust.MoulinMajority.Funs.CoreSrcSliceCmp
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::committee::KEY]
    Source: 'moulin/majority/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.committee.KEY : Std.Usize := 64#usize

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::session]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Task.session_loop.body
  (nonces : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let i1 ← committee.KEY * i
    let i2 ← i + 1#usize
    let i3 ← committee.KEY * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) nonces { start := i1, «end» := i3 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let parts1 ← alloc.vec.Vec.push parts v
    ok (cont (iter1, parts1))

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::session]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Task.session_loop
  (iter : core.ops.range.Range Std.Usize) (nonces : Slice Std.U8)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => committee.Task.session_loop.body nonces iter1
      parts1)
    (iter, parts)

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::session]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.session
  (self : committee.Task) (nonces : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let parts ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.parts
  let i := Slice.len nonces
  let i1 ← i / committee.KEY
  let parts1 ←
    committee.Task.session_loop { start := 0#usize, «end» := i1 } nonces parts
  let s := alloc.vec.Vec.deref parts1
  moulin_core.hash.hash_owned suite.SESSION s

/-- [moulin_majority::committee::KEM_KEY]
    Source: 'moulin/majority/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.committee.KEM_KEY : Std.Usize := 1568#usize

/-- [moulin_majority::committee::CONTEXT]
    Source: 'moulin/majority/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.committee.CONTEXT : Std.Usize := 96#usize

/-- [moulin_majority::committee::PARAMETERS]
    Source: 'moulin/majority/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.committee.PARAMETERS : Std.U8 := 97#u8

/-- [moulin_majority::committee::SHARE]
    Source: 'moulin/majority/src/committee.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.committee.SHARE : Std.Usize := 2944#usize

/-- [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Form}::clone]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Form.Insts.CoreCloneClone.clone
  (self : committee.Form) : Result committee.Form := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.header)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.context)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.f)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.version
  let a ← core.array.CloneArray.clone core.clone.CloneUsize self.held
  let a1 ←
    core.array.CloneArray.clone (core.clone.CloneArray 2#usize
      core.clone.CloneUsize) self.key_extra
  ok
    {
      header := i,
      context := i1,
      f := i2,
      version := v,
      held := a,
      key_extra := a1
    }

/-- [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Committee}::clone]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.Insts.CoreCloneClone.clone
  (self : committee.Committee) : Result committee.Committee := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.bytes
  let f ← committee.Form.Insts.CoreCloneClone.clone self.form
  ok { bytes := v, form := f }

/-- Trait implementation: [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Committee}]
    Source: 'moulin/majority/src/committee.rs' -/
@[reducible]
def _root_.moulin_majority.committee.Committee.Insts.CoreCloneClone : core.clone.Clone
  committee.Committee := {
  clone := committee.Committee.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::committee::{impl core::fmt::Debug for moulin_majority::committee::Form}::fmt]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Form.Insts.CoreFmtDebug.fmt
  (self : committee.Form) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.header
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.context
  let dyn2 := Dyn.mk _ core.fmt.DebugUsize self.f
  let dyn3 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) self.version
  let dyn4 :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 2#usize core.fmt.DebugUsize) self.held
  let dyn5 :=
    Dyn.mk _ (core.fmt.DebugShared (Array.Insts.CoreFmtDebug 2#usize
      (Array.Insts.CoreFmtDebug 2#usize core.fmt.DebugUsize))) self.key_extra
  let values :=
    Array.to_slice (Array.make 6#usize [ dyn, dyn1, dyn2, dyn3, dyn4, dyn5 ])
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [
        Rust.toStr "header", Rust.toStr "context", Rust.toStr "f", Rust.toStr "version", Rust.toStr
        "held", Rust.toStr "key_extra"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Form") s values

/-- Trait implementation: [moulin_majority::committee::{impl core::fmt::Debug for moulin_majority::committee::Form}]
    Source: 'moulin/majority/src/committee.rs' -/
@[reducible]
def _root_.moulin_majority.committee.Form.Insts.CoreFmtDebug : core.fmt.Debug committee.Form := {
  fmt := committee.Form.Insts.CoreFmtDebug.fmt
}

/-- [moulin_majority::committee::{impl core::fmt::Debug for moulin_majority::committee::Committee}::fmt]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.Insts.CoreFmtDebug.fmt
  (self : committee.Committee) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) self.bytes
  let dyn1 :=
    Dyn.mk _ (core.fmt.DebugShared committee.Form.Insts.CoreFmtDebug) self.form
  core.fmt.Formatter.debug_struct_field2_finish f (Rust.toStr "Committee") (Rust.toStr
    "bytes") dyn (Rust.toStr "form") dyn1

/-- Trait implementation: [moulin_majority::committee::{impl core::fmt::Debug for moulin_majority::committee::Committee}]
    Source: 'moulin/majority/src/committee.rs' -/
@[reducible]
def _root_.moulin_majority.committee.Committee.Insts.CoreFmtDebug : core.fmt.Debug committee.Committee
  := {
  fmt := committee.Committee.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Form}]
    Source: 'moulin/majority/src/committee.rs' -/
@[reducible]
def _root_.moulin_majority.committee.Form.Insts.CoreCloneClone : core.clone.Clone committee.Form := {
  clone := committee.Form.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::committee::sized]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.sized_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (sized : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sized)
  | some i =>
    if sized
    then
      let v ← Slice.index_usize keys i
      let i1 := alloc.vec.Vec.len v
      ok (cont (iter1, i1 = committee.KEM_KEY))
    else ok (cont (iter1, false))

/-- [moulin_majority::committee::sized]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.sized_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (sized : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sized1) => committee.sized_loop.body keys iter1 sized1)
    (iter, sized)

/-- [moulin_majority::committee::sized]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.sized (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  let i1 := Slice.len keys
  committee.sized_loop { start := 0#usize, «end» := i1 } keys (i <= 128#usize)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::key]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.key
  (self : committee.Committee) (index : Std.U8) : Result (Slice Std.U8) := do
  let i ← lift (UScalar.cast .Usize index)
  let i1 ← committee.KEM_KEY * i
  let «end» ← self.form.header + i1
  let i2 ← «end» - committee.KEM_KEY
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.bytes { start := i2, «end» }

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::f]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.f (self : committee.Committee) : Result Std.Usize := do
  ok self.form.f

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::t]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.t (self : committee.Committee) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.bytes 0#usize
  ok (UScalar.cast .Usize i)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::least]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.least
  (self : committee.Committee) : Result Std.Usize := do
  let i ← committee.Committee.t self
  let i1 ← committee.Committee.f self
  let i2 ← 2#usize * i1
  if i > i2
  then committee.Committee.t self
  else let i3 ← committee.Committee.f self
       let i4 ← 2#usize * i3
       i4 + 1#usize

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::with]: loop body 1:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Committee.with_loop0_loop0.body
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (a : Array Std.Usize 2#usize)
  (a1 : Array (Array Std.Usize 2#usize) 2#usize) (i3 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (distinct : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done distinct)
  | some j =>
    if distinct
    then
      let i4 ← lift (UScalar.cast .U8 i3)
      let i5 ← i4 + 1#u8
      let s ←
        committee.Committee.key
          {
            bytes := v,
            form :=
              {
                header := i,
                context := i1,
                f := i2,
                version := v1,
                held := a,
                key_extra := a1
              }
          } i5
      let i6 ← lift (UScalar.cast .U8 j)
      let i7 ← i6 + 1#u8
      let s1 ←
        committee.Committee.key
          {
            bytes := v,
            form :=
              {
                header := i,
                context := i1,
                f := i2,
                version := v1,
                held := a,
                key_extra := a1
              }
          } i7
      let distinct1 ←
        core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1
      ok (cont (iter1, distinct1))
    else ok (cont (iter1, false))

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::with]: loop 1:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Committee.with_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (a : Array Std.Usize 2#usize) (a1 : Array (Array Std.Usize 2#usize) 2#usize)
  (distinct : Bool) (i3 : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, distinct1) => committee.Committee.with_loop0_loop0.body v i i1
      i2 v1 a a1 i3 iter1 distinct1)
    (iter, distinct)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::with]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Committee.with_loop0.body
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (a : Array Std.Usize 2#usize)
  (a1 : Array (Array Std.Usize 2#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (distinct : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done distinct)
  | some i3 =>
    let distinct1 ←
      committee.Committee.with_loop0_loop0 { start := 0#usize, «end» := i3 } v
        i i1 i2 v1 a a1 distinct i3
    ok (cont (iter1, distinct1))

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::with]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Committee.with_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (a : Array Std.Usize 2#usize) (a1 : Array (Array Std.Usize 2#usize) 2#usize)
  (distinct : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, distinct1) => committee.Committee.with_loop0.body v i i1 i2 v1
      a a1 iter1 distinct1)
    (iter, distinct)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::with]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.with
  (bytes : Slice Std.U8) (form : committee.Form) :
  Result (Option committee.Committee)
  := do
  let i := Slice.len bytes
  if i < 2#usize
  then ok none
  else
    let i1 ← Slice.index_usize bytes 1#usize
    let n ← lift (UScalar.cast .Usize i1)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
    let i2 ← committee.Committee.least { bytes := v, form }
    if n < i2
    then ok none
    else
      if n > 128#usize
      then ok none
      else
        let i3 := Slice.len bytes
        let i4 ← committee.KEM_KEY * n
        let i5 ← form.header + i4
        let i6 ← i5 + form.context
        if i3 != i6
        then ok none
        else
          let distinct ←
            committee.Committee.with_loop0 { start := 1#usize, «end» := n } v
              form.header form.context form.f form.version form.held
              form.key_extra true
          if distinct
          then ok (some { bytes := v, form })
          else ok none

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::read]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.read
  (bytes : Slice Std.U8) : Result (Option committee.Committee) := do
  let i := Slice.len bytes
  if i < 3#usize
  then ok none
  else
    let i1 ← Slice.index_usize bytes 0#usize
    if i1 < 3#u8
    then ok none
    else
      let i2 ← Slice.index_usize bytes 2#usize
      if i2 != committee.PARAMETERS
      then ok none
      else
        let i3 ← Slice.index_usize bytes 0#usize
        let i4 ← lift (UScalar.cast .Usize i3)
        let i5 ← i4 - 1#usize
        let f ← i5 / 2#usize
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 suite.VERSION
        let i6 ← moulin_core.fips.LEN_L
        let a := Array.repeat 2#usize 0#usize
        let a1 := Array.repeat 2#usize a
        committee.Committee.with bytes
          {
            header := 3#usize,
            context := committee.CONTEXT,
            f,
            version := v,
            held := (Array.make 2#usize [ committee.SHARE, i6 ]),
            key_extra := a1
          }

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::new]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Committee.new_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let v ← Slice.index_usize keys i
    let s := alloc.vec.Vec.deref v
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::new]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Committee.new_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => committee.Committee.new_loop.body keys iter1
      bytes1)
    (iter, bytes)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::new]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.new
  (t : Std.U8) (keys : Slice (alloc.vec.Vec Std.U8))
  (context : Array Std.U8 96#usize) :
  Result (Option committee.Committee)
  := do
  let b ← committee.sized keys
  if b
  then
    let i := Slice.len keys
    let i1 ← lift (UScalar.cast .U8 i)
    let s ←
      lift (Array.to_slice
        (Array.make 3#usize [ t, i1, committee.PARAMETERS ]))
    let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i2 := Slice.len keys
    let bytes1 ←
      committee.Committee.new_loop { start := 0#usize, «end» := i2 } keys bytes
    let s1 ← lift (Array.to_slice context)
    let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s1
    let s2 := alloc.vec.Vec.deref bytes2
    committee.Committee.read s2
  else ok none

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::form]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.impl.form
  (self : committee.Committee) : Result committee.Form := do
  ok self.form

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::bytes]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.impl.bytes
  (self : committee.Committee) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.bytes)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::hash]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.hash
  (self : committee.Committee) : Result (Array Std.U8 64#usize) := do
  let s := alloc.vec.Vec.deref self.bytes
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  moulin_core.hash.hash suite.COMMITTEE s1

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::n]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.n (self : committee.Committee) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.bytes 1#usize
  ok (UScalar.cast .Usize i)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::is_own]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.is_own (self : committee.Committee) : Result Bool := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
      self.form.version ()
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
      Std.U8) suite.VERSION ()
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::admits]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Committee.admits_loop.body
  (indices : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (last : Std.U8) (rises : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Bool)
    (Std.U8 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (last, rises))
  | some i =>
    let rises1 : Bool ←
      if rises
      then do
           let i1 ← Slice.index_usize indices i
           ok (last < i1)
      else ok false
    let last1 ← Slice.index_usize indices i
    ok (cont (iter1, last1, rises1))

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::admits]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Committee.admits_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.U8)
  (last : Std.U8) (rises : Bool) :
  Result (Std.U8 × Bool)
  := do
  loop
    (fun (iter1, last1, rises1) => committee.Committee.admits_loop.body indices
      iter1 last1 rises1)
    (iter, last, rises)

/-- [moulin_majority::committee::{moulin_majority::committee::Committee}::admits]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Committee.admits
  (self : committee.Committee) (indices : Slice Std.U8) : Result Bool := do
  let i := Slice.len indices
  let (last, rises) ←
    committee.Committee.admits_loop { start := 0#usize, «end» := i } indices
      0#u8 true
  if rises
  then
    let i1 := Slice.len indices
    let i2 ← committee.Committee.t self
    if i1 >= i2
    then
      let i3 ← lift (UScalar.cast .Usize last)
      let i4 ← committee.Committee.n self
      ok (i3 <= i4)
    else ok false
  else ok false

/-- [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Shared}::clone]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Shared.Insts.CoreCloneClone.clone
  (self : committee.Shared) : Result committee.Shared := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  let c ← committee.Committee.Insts.CoreCloneClone.clone self.committee
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone self.key
  ok { «name» := a, committee := c, key := pk }

/-- Trait implementation: [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Shared}]
    Source: 'moulin/majority/src/committee.rs' -/
@[reducible]
def _root_.moulin_majority.committee.Shared.Insts.CoreCloneClone : core.clone.Clone committee.Shared
  := {
  clone := committee.Shared.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::committee::key_parts]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.key_parts
  (key1 : moulin_core.fips.PublicKey) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let m ← moulin_core.fips.PublicKey.impl.matrix key1
  let a ← moulin_core.fips.Matrix.impl.rho m
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let parts ← alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v
  let s1 ← moulin_core.fips.PublicKey.impl.t key1
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1
  let parts1 ← alloc.vec.Vec.push parts v1
  let m1 ← moulin_core.fips.PublicKey.impl.matrix key1
  let s2 ← moulin_core.fips.PublicKey.impl.t key1
  let i ← moulin_core.fips.LEN_L
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fq) s2 { «end» := i }
  let s4 ← moulin_core.fips.Matrix.times m1 s3
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s5
  let s6 := alloc.vec.Vec.deref v3
  let s7 ← lift (Array.to_slice (Array.make 1#usize [ s6 ]))
  let a1 ← moulin_core.hash.hash suite.IMAGE s7
  let s8 ← lift (Array.to_slice a1)
  let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
  alloc.vec.Vec.push parts1 v4

/-- [moulin_majority::committee::key_hash]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.key_hash
  (key1 : moulin_core.fips.PublicKey) : Result (Array Std.U8 64#usize) := do
  let v ← committee.key_parts key1
  let s := alloc.vec.Vec.deref v
  moulin_core.hash.hash_owned suite.KEY_HASH s

/-- [moulin_majority::committee::{moulin_majority::committee::Share}::write]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Share.write
  (self : committee.Share) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mod_p
  let s := alloc.vec.Vec.deref v
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let p ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.mod_q
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s1
  let q ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let s2 ← moulin_core.fips.PublicKey.impl.t self.public.key
  let t ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
  let m ← moulin_core.fips.PublicKey.impl.matrix self.public.key
  let rho ← moulin_core.fips.Matrix.impl.rho m
  let s3 ← lift (Array.to_slice self.public.name)
  let s4 ← committee.Committee.impl.bytes self.public.committee
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ self.index ]))
  let s6 ← lift (Array.to_slice rho)
  let s7 := alloc.vec.Vec.deref t
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) p
  let s8 := alloc.vec.Vec.deref v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) q
  let s9 := alloc.vec.Vec.deref v5
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.pair_keys
  let s10 := alloc.vec.Vec.deref v6
  let s11 ←
    lift (Array.to_slice
      (Array.make 8#usize [ s3, s4, s5, s6, s7, s8, s9, s10 ]))
  let bytes ← moulin_core.hash.encode s11
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  let s12 := alloc.vec.Vec.deref v7
  let s13 ← lift (Array.to_slice (Array.make 1#usize [ s12 ]))
  let «end» ← moulin_core.hash.hash suite.RECORD s13
  let s14 ← lift (Array.to_slice «end»)
  moulin_core.secret.SecretVec.extend_from_slice
    U8.Insts.ZeroizeDefaultIsZeroes bytes s14

/-- [moulin_majority::committee::{moulin_majority::committee::Share}::intact]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Share.intact
  (bytes : Slice Std.U8) : Result (Option Std.Usize) := do
  let i := Slice.len bytes
  if i < 64#usize
  then ok none
  else
    let i1 := Slice.len bytes
    let «end» ← i1 - 64#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes { «end» }
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← moulin_core.hash.hash suite.RECORD s1
    let s2 ← lift (Array.to_slice a)
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := «end» }
    let b ← channel.same s2 s3
    if b
    then ok (some «end»)
    else ok none

/-- [moulin_majority::committee::{moulin_majority::committee::Share}::read_on]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Share.read_on
  (bytes : Slice Std.U8) (committee1 : committee.Committee) :
  Result (Option committee.Share)
  := do
  let o ← committee.Share.intact bytes
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := val }
    let o1 ← moulin_core.hash.spans s 8#usize
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val1 0#usize
      let s2 ← moulin_core.hash.Span.of s1 bytes
      let o2 ← moulin_core.hash.digest s2
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val1 2#usize
        let index ← moulin_core.hash.Span.of s3 bytes
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val1 3#usize
        let rho ← moulin_core.hash.Span.of s4 bytes
        let s5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val1 4#usize
        let t ← moulin_core.hash.Span.of s5 bytes
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val1 5#usize
        let p ← moulin_core.hash.Span.of s6 bytes
        let s7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val1 6#usize
        let q ← moulin_core.hash.Span.of s7 bytes
        let s8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val1 7#usize
        let keys ← moulin_core.hash.Span.of s8 bytes
        let i := Slice.len index
        if i != 1#usize
        then ok none
        else
          let i1 ← Slice.index_usize index 0#usize
          if i1 < 1#u8
          then ok none
          else
            let i2 ← Slice.index_usize index 0#usize
            let i3 ← lift (UScalar.cast .Usize i2)
            let i4 ← committee.Committee.n committee1
            if i3 > i4
            then ok none
            else
              let i5 := Slice.len keys
              let i6 ← committee.Committee.n committee1
              let i7 ← committee.KEY * i6
              if i5 != i7
              then ok none
              else
                let i8 ← Array.index_usize committee1.form.held 0#usize
                let v ← moulin_core.pack.Vector.values i8
                let s9 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
                let b ← moulin_core.pack.fits s9 p
                let formed : Bool ←
                  if b
                  then
                    do
                    let i9 ← Array.index_usize committee1.form.held 1#usize
                    let v1 ← moulin_core.pack.Vector.values_q i9
                    let s10 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
                    moulin_core.pack.fits s10 q
                  else ok false
                if formed
                then
                  let s10 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      moulin_core.hash.Span) val1 1#usize
                  let s11 ← moulin_core.hash.Span.of s10 bytes
                  let s12 ← committee.Committee.impl.bytes committee1
                  let b1 ←
                    core.cmp.impls.PartialEqShared.ne
                      (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)
                      s11 s12
                  if b1
                  then ok none
                  else
                    let i9 ← moulin_core.fips.LEN_K
                    let v1 ← moulin_core.pack.Vector.values_q i9
                    let s13 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
                    let b2 ← moulin_core.pack.fits s13 t
                    if b2
                    then
                      let r ←
                        core.array.TryFromArrayCopySlice.try_from 32#usize
                          core.marker.CopyU8 rho
                      let o3 ← core.result.Result.ok r
                      let cf3 ←
                        core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
                      match cf3 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        let m ← moulin_core.fips.Matrix.expand val3
                        let v2 ←
                          moulin_core.pack.read_values
                            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar t
                        let key1 ← moulin_core.fips.PublicKey.new m v2
                        let mod_p ←
                          moulin_core.secret.Secret.new
                            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
                            (alloc.vec.Vec.new moulin_core.field.Fp)
                        let mod_q ←
                          moulin_core.secret.Secret.new
                            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)
                            (alloc.vec.Vec.new moulin_core.field.Fq)
                        let (v3, deref_mut_back) ←
                          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
                            mod_p
                        let v4 ←
                          moulin_core.pack.read_into
                            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar p
                            v3
                        let (v5, deref_mut_back1) ←
                          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)
                            mod_q
                        let v6 ←
                          moulin_core.pack.read_into
                            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q
                            v5
                        let i10 ← Slice.index_usize index 0#usize
                        let mod_p1 := deref_mut_back v4
                        let mod_q1 := deref_mut_back1 v6
                        let v7 ←
                          alloc.slice.Slice.to_vec core.clone.CloneU8 keys
                        let s14 ←
                          moulin_core.secret.Secret.new
                            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                            U8.Insts.ZeroizeDefaultIsZeroes) v7
                        ok (some
                          {
                            «public» :=
                              {
                                «name» := val2,
                                committee := committee1,
                                key := key1
                              },
                            index := i10,
                            mod_p := mod_p1,
                            mod_q := mod_q1,
                            pair_keys := s14
                          })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                          committee.Share residual
                    else ok none
                else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          committee.Share residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        committee.Share residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      committee.Share residual

/-- [moulin_majority::committee::{moulin_majority::committee::Share}::read]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Share.read
  (bytes : Slice Std.U8) : Result (Option committee.Share) := do
  let o ← committee.Share.intact bytes
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := val }
    let o1 ← moulin_core.hash.spans s 8#usize
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val1 1#usize
      let s2 ← moulin_core.hash.Span.of s1 bytes
      let o2 ← committee.Committee.read s2
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        committee.Share.read_on bytes val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          committee.Share residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        committee.Share residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      committee.Share residual

/-- [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Task}::clone]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.Insts.CoreCloneClone.clone
  (self : committee.Task) : Result committee.Task := do
  let g ← group.Group.Insts.CoreCloneClone.clone self.group
  let i ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let a ← core.array.CloneArray.clone core.clone.CloneUsize self.extra
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.audits)
  let p ← moulin_core.params.Params.Insts.CoreCloneClone.clone self.params
  let b ← lift (core.clone.impls.CloneBool.clone self.sealed)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.parts
  ok
    {
      group := g,
      attempts := i,
      extra := a,
      audits := i1,
      params := p,
      sealed := b,
      parts := v
    }

/-- Trait implementation: [moulin_majority::committee::{impl core::clone::Clone for moulin_majority::committee::Task}]
    Source: 'moulin/majority/src/committee.rs' -/
@[reducible]
def _root_.moulin_majority.committee.Task.Insts.CoreCloneClone : core.clone.Clone committee.Task := {
  clone := committee.Task.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::committee::counted]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.counted
  (numbers : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len numbers
  let i1 ← lift (UScalar.cast .U8 i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out numbers

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::of]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.of
  (group1 : group.Group) (attempts : Std.Usize)
  (committee1 : committee.Committee) (set : alloc.vec.Vec Std.U8)
  («name» : Slice Std.U8) :
  Result committee.Task
  := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 committee1.form.version
  let parts ← alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v
  let i := read_discriminant group1.kind
  let i1 ← lift (IScalar.hcast .U8 i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let parts1 ← alloc.vec.Vec.push parts v1
  let i2 ← lift (UScalar.cast .U8 attempts)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let parts2 ← alloc.vec.Vec.push parts1 v2
  let a ← committee.Committee.hash committee1
  let s2 ← lift (Array.to_slice a)
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  let parts3 ← alloc.vec.Vec.push parts2 v3
  let parts4 ← alloc.vec.Vec.push parts3 set
  let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 «name»
  let parts5 ← alloc.vec.Vec.push parts4 v4
  let a1 := Array.repeat 2#usize 0#usize
  let p ← suite.PARAMS
  ok
    {
      group := group1,
      attempts,
      extra := a1,
      audits := 0#usize,
      params := p,
      sealed := false,
      parts := parts5
    }

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::keygen]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Task.keygen_loop.body
  (iter : core.ops.range.Range Std.Usize) (old : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done old)
  | some i =>
    let i1 ← lift (UScalar.cast .U8 i)
    let old1 ← alloc.vec.Vec.push old i1
    ok (cont (iter1, old1))

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::keygen]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Task.keygen_loop
  (iter : core.ops.range.Range Std.Usize) (old : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, old1) => committee.Task.keygen_loop.body iter1 old1)
    (iter, old)

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::keygen]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.keygen
  (committee1 : committee.Committee) : Result committee.Task := do
  let i ← committee.Committee.n committee1
  let i1 ← i + 1#usize
  let old ←
    committee.Task.keygen_loop { start := 1#usize, «end» := i1 }
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref old
  let set ← committee.counted s
  let i2 := alloc.vec.Vec.len old
  let holders ← group.span 0#usize i2
  let i3 ← committee.Committee.f committee1
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  committee.Task.of
    {
      kind := group.Kind.KeyGen,
      old,
      new := 0#usize,
      f := i3,
      new_f := 0#usize,
      k := 0#usize,
      holders,
      joining := (alloc.vec.Vec.new Std.U8)
    } 0#usize committee1 set s1

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::sized]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.sized
  (on : committee.Shared) (set : Slice Std.U8) (attempts : Std.Usize)
  (k : Std.Usize) (w : Std.Usize) :
  Result (Option committee.Task)
  := do
  let f ← committee.Committee.f on.committee
  let packs : Bool ←
    if k >= 2#usize
    then
      do
      let i ← f + k
      let i1 ← i - 1#usize
      let i2 ← 2#usize * i1
      let i3 := Slice.len set
      if i2 < i3
      then
        let i4 ← committee.Committee.least on.committee
        if i4 <= w
        then let i5 := Slice.len set
             ok (w <= i5)
        else ok false
      else ok false
    else ok false
  let b ← committee.Committee.admits on.committee set
  if b
  then
    let i := Slice.len set
    let i1 ← committee.Committee.least on.committee
    if i < i1
    then ok none
    else
      if attempts < 1#usize
      then ok none
      else
        if attempts > 255#usize
        then ok none
        else
          if k = 0#usize
          then
            let (kind, holders) ←
              if k = 0#usize
              then
                do
                let i2 := Slice.len set
                let v ← group.span 0#usize i2
                ok (group.Kind.Plain, v)
              else do
                   let v ← group.span 0#usize w
                   ok (group.Kind.Packed, v)
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 set
            let v1 ← committee.counted set
            let s ← lift (Array.to_slice on.name)
            let task ←
              committee.Task.of
                {
                  kind,
                  old := v,
                  new := 0#usize,
                  f,
                  new_f := 0#usize,
                  k,
                  holders,
                  joining := (alloc.vec.Vec.new Std.U8)
                } attempts on.committee v1 s
            let attempts1 ←
              if k = 0#usize
              then ok attempts
              else
                do
                let i2 ← attempts / 4#usize
                core.cmp.Ord.max.trait_default core.cmp.OrdUsize i2 4#usize
            let v2 ←
              if k > 0#usize
              then
                do
                let i2 ← lift (UScalar.cast .U8 k)
                let i3 ← lift (UScalar.cast .U8 w)
                let s1 ← lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
                let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
                alloc.vec.Vec.push task.parts v3
              else ok task.parts
            let a ← committee.key_hash on.key
            let s1 ← lift (Array.to_slice a)
            let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
            let v4 ← alloc.vec.Vec.push v2 v3
            ok (some { task with audits := attempts1, parts := v4 })
          else
            if packs
            then
              let (kind, holders) ←
                if k = 0#usize
                then
                  do
                  let i2 := Slice.len set
                  let v ← group.span 0#usize i2
                  ok (group.Kind.Plain, v)
                else do
                     let v ← group.span 0#usize w
                     ok (group.Kind.Packed, v)
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 set
              let v1 ← committee.counted set
              let s ← lift (Array.to_slice on.name)
              let task ←
                committee.Task.of
                  {
                    kind,
                    old := v,
                    new := 0#usize,
                    f,
                    new_f := 0#usize,
                    k,
                    holders,
                    joining := (alloc.vec.Vec.new Std.U8)
                  } attempts on.committee v1 s
              let attempts1 ←
                if k = 0#usize
                then ok attempts
                else
                  do
                  let i2 ← attempts / 4#usize
                  core.cmp.Ord.max.trait_default core.cmp.OrdUsize i2 4#usize
              let v2 ←
                if k > 0#usize
                then
                  do
                  let i2 ← lift (UScalar.cast .U8 k)
                  let i3 ← lift (UScalar.cast .U8 w)
                  let s1 ←
                    lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
                  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
                  alloc.vec.Vec.push task.parts v3
                else ok task.parts
              let a ← committee.key_hash on.key
              let s1 ← lift (Array.to_slice a)
              let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
              let v4 ← alloc.vec.Vec.push v2 v3
              ok (some { task with audits := attempts1, parts := v4 })
            else ok none
  else ok none

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::batch]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.batch
  (on : committee.Shared) (set : Slice Std.U8) (attempts : Std.Usize)
  (k : Std.Usize) (w : Std.Usize) :
  Result (Option committee.Task)
  := do
  let i ← attempts % 4#usize
  if i != 0#usize
  then ok none
  else
    if attempts > 32#usize
    then ok none
    else committee.Task.sized on set attempts k w

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::reshare]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Task.reshare_loop.body
  (set : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (wide : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let i1 ← Slice.index_usize set i
    let s ← lift (Array.to_slice (Array.make 2#usize [ i1, 0#u8 ]))
    let wide1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 wide s
    ok (cont (iter1, wide1))

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::reshare]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Task.reshare_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.U8)
  (wide : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, wide1) => committee.Task.reshare_loop.body set iter1 wide1)
    (iter, wide)

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::reshare]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.reshare
  (on : committee.Shared) (set : Slice Std.U8) («to» : committee.Committee) :
  Result (Option committee.Task)
  := do
  let b ← committee.Committee.admits on.committee set
  if b
  then
    let a ← committee.Committee.hash «to»
    let a1 ← committee.Committee.hash on.committee
    let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
    if b1
    then ok none
    else
      let i := Slice.len set
      let i1 ← lift (UScalar.cast .U8 i)
      let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
      let wide ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let i2 := Slice.len set
      let wide1 ←
        committee.Task.reshare_loop { start := 0#usize, «end» := i2 } set wide
      let old ← alloc.slice.Slice.to_vec core.clone.CloneU8 set
      let i3 := Slice.len set
      let holders ← group.span 0#usize i3
      let f ← committee.Committee.f on.committee
      let t ← committee.Task.keygen «to»
      let i4 ← committee.Committee.n «to»
      let i5 ← committee.Committee.f «to»
      let s1 ← lift (Array.to_slice on.name)
      let task ←
        committee.Task.of
          {
            kind := group.Kind.Reshare,
            old,
            new := i4,
            f,
            new_f := i5,
            k := 0#usize,
            holders,
            joining := t.group.old
          } 0#usize on.committee wide1 s1
      let a2 ← committee.Committee.hash «to»
      let s2 ← lift (Array.to_slice a2)
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let v1 ← alloc.vec.Vec.push task.parts v
      let a3 ← committee.key_hash on.key
      let s3 ← lift (Array.to_slice a3)
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      let v3 ← alloc.vec.Vec.push v1 v2
      ok (some { task with parts := v3 })
  else ok none

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::suits]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.suits
  (self : committee.Task) (on : committee.Shared) : Result Bool := do
  let i ← committee.Committee.f on.committee
  let sized : Bool ←
    if self.group.f = i
    then
      do
      let s := alloc.vec.Vec.deref self.group.old
      let b ← committee.Committee.admits on.committee s
      if b
      then
        let i1 := alloc.vec.Vec.len self.group.holders
        let i2 ← committee.Committee.least on.committee
        ok (i1 >= i2)
      else ok false
    else ok false
  if sized
  then
    let i1 := alloc.vec.Vec.len self.parts
    if i1 > 5#usize
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.parts 3#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v ()
      let a ← committee.Committee.hash on.committee
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
      if b
      then
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.parts 5#usize
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U8) v1 ()
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) on.name ()
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 s3
      else ok false
    else ok false
  else ok false

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::write]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.write
  (self : committee.Task) : Result (alloc.vec.Vec Std.U8) := do
  let s := alloc.vec.Vec.deref self.parts
  let s1 ← moulin_core.hash.encode_owned s
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v
  alloc.slice.Slice.to_vec core.clone.CloneU8 s2

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::read_batch]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.read_batch
  (bytes : Slice Std.U8) (on : committee.Shared) :
  Result (Option committee.Task)
  := do
  let o ← moulin_core.hash.spans_most bytes 8#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    if i < 7#usize
    then ok none
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val 2#usize
      let s1 ← moulin_core.hash.Span.of s bytes
      let i1 := Slice.len s1
      if i1 != 1#usize
      then ok none
      else
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val 4#usize
        let s3 ← moulin_core.hash.Span.of s2 bytes
        let b ← core.slice.Slice.is_empty s3
        if b
        then ok none
        else
          let i2 := alloc.vec.Vec.len val
          let shape ←
            if i2 = 8#usize
            then
              do
              let s4 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  moulin_core.hash.Span) val 6#usize
              moulin_core.hash.Span.of s4 bytes
            else let a := Array.repeat 2#usize 0#u8
                 ok (Array.to_slice a)
          let i3 := Slice.len shape
          if i3 != 2#usize
          then ok none
          else
            let s4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.hash.Span) val 4#usize
            let s5 ← moulin_core.hash.Span.of s4 bytes
            let set ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s5
                { start := 1#usize }
            let s6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.hash.Span) val 2#usize
            let s7 ← moulin_core.hash.Span.of s6 bytes
            let i4 ← Slice.index_usize s7 0#usize
            let attempts ← lift (UScalar.cast .Usize i4)
            let i5 ← Slice.index_usize shape 0#usize
            let i6 ← lift (UScalar.cast .Usize i5)
            let i7 ← Slice.index_usize shape 1#usize
            let i8 ← lift (UScalar.cast .Usize i7)
            let o1 ← committee.Task.batch on set attempts i6 i8
            let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let v ← committee.Task.write val1
              let b1 ←
                alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                  core.cmp.PartialEqU8 v bytes
              if b1
              then ok (some val1)
              else ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                committee.Task residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      committee.Task residual

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::read_reshare]: loop body 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.committee.Task.read_reshare_loop.body
  (wide : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (set : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + 1#usize
    let i3 ← Slice.index_usize wide i2
    let set1 ← alloc.vec.Vec.push set i3
    ok (cont (iter1, set1))

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::read_reshare]: loop 0:
    Source: 'moulin/majority/src/committee.rs' -/
@[rust_loop]
def _root_.moulin_majority.committee.Task.read_reshare_loop
  (iter : core.ops.range.Range Std.Usize) (wide : Slice Std.U8)
  (set : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, set1) => committee.Task.read_reshare_loop.body wide iter1
      set1)
    (iter, set)

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::read_reshare]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.read_reshare
  (bytes : Slice Std.U8) (on : committee.Shared) («to» : committee.Committee) :
  Result (Option committee.Task)
  := do
  let o ← moulin_core.hash.spans bytes 8#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Span) val 4#usize
    let wide ← moulin_core.hash.Span.of s bytes
    let i := Slice.len wide
    let i1 ← i / 2#usize
    let set ←
      committee.Task.read_reshare_loop { start := 0#usize, «end» := i1 } wide
        (alloc.vec.Vec.new Std.U8)
    let s1 := alloc.vec.Vec.deref set
    let o1 ← committee.Task.reshare on s1 «to»
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ← committee.Task.write val1
      let b ←
        alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
          core.cmp.PartialEqU8 v bytes
      if b
      then ok (some val1)
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        committee.Task residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      committee.Task residual

/-- [moulin_majority::committee::{moulin_majority::committee::Task}::context]:
    Source: 'moulin/majority/src/committee.rs' -/
def _root_.moulin_majority.committee.Task.context
  (self : committee.Task) : Result (alloc.vec.Vec Std.U8) := do
  if self.group.new = 0#usize
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.parts 3#usize
    alloc.vec.CloneVec.clone core.clone.CloneU8 v
  else
    let s := alloc.vec.Vec.deref self.parts
    let a ← moulin_core.hash.hash_owned suite.TASK s
    let s1 ← lift (Array.to_slice a)
    alloc.slice.Slice.to_vec core.clone.CloneU8 s1

end moulin_majority
