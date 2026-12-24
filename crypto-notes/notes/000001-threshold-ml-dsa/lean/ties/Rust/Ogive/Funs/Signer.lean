-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Sets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::signer::{ogive::signer::Signer}::key]:
    Source: 'ogive/src/signer.rs' -/
def _root_.ogive.signer.Signer.key
  (self : signer.Signer) (l : Std.U16) : Result (Array Std.U8 32#usize) := do
  let i ← lift (core.convert.num.FromUsizeU16.from l)
  let i1 ← i - 1#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped (Array
    Std.U8 32#usize))) self.keys i1

/-- [ogive::signer::{ogive::signer::Signer}::scaled]:
    Source: 'ogive/src/signer.rs' -/
def _root_.ogive.signer.Signer.scaled
  (self : signer.Signer) : Result rime.parts.Vector := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      rime.parts.Vector) self.pieces 0#usize
  rime.parts.scaled 65#u8 v

/-- [ogive::signer::add_times]: loop body 1:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop_body]
def _root_.ogive.signer.add_times_loop0_loop0.body
  (weight : Std.I32) (x : rime.parts.Vector) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (one : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done one)
  | some i =>
    let a ← Slice.index_usize one l
    let i1 ← Array.index_usize a i
    let s ← rime.parts.Vector.one x
    let a1 ← Slice.index_usize s l
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (core.num.I32.wrapping_mul weight i2)
    let i4 ← lift (core.num.I32.wrapping_add i1 i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize one l
    let a3 ← Array.update a2 i i4
    let s1 := index_mut_back a3
    ok (cont (iter1, s1))

/-- [ogive::signer::add_times]: loop 1:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop]
def _root_.ogive.signer.add_times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (x : rime.parts.Vector) (one : Slice (Array Std.I32 256#usize))
  (l : Std.Usize) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, one1) => signer.add_times_loop0_loop0.body weight x l iter1
      one1)
    (iter, one)

/-- [ogive::signer::add_times]: loop body 0:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop_body]
def _root_.ogive.signer.add_times_loop0.body
  (weight : Std.I32) (x : rime.parts.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (one : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done one)
  | some l =>
    let one1 ←
      signer.add_times_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        weight x one l
    ok (cont (iter1, one1))

/-- [ogive::signer::add_times]: loop 0:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop]
def _root_.ogive.signer.add_times_loop0
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (x : rime.parts.Vector) (one : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, one1) => signer.add_times_loop0.body weight x iter1 one1)
    (iter, one)

/-- [ogive::signer::add_times]: loop body 3:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop_body]
def _root_.ogive.signer.add_times_loop1_loop0.body
  (weight : Std.I32) (x : rime.parts.Vector) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (two : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done two)
  | some i =>
    let a ← Slice.index_usize two l
    let i1 ← Array.index_usize a i
    let s ← rime.parts.Vector.two x
    let a1 ← Slice.index_usize s l
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (core.num.I32.wrapping_mul weight i2)
    let i4 ← lift (core.num.I32.wrapping_add i1 i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize two l
    let a3 ← Array.update a2 i i4
    let s1 := index_mut_back a3
    ok (cont (iter1, s1))

/-- [ogive::signer::add_times]: loop 3:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop]
def _root_.ogive.signer.add_times_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (x : rime.parts.Vector) (two : Slice (Array Std.I32 256#usize))
  (l : Std.Usize) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, two1) => signer.add_times_loop1_loop0.body weight x l iter1
      two1)
    (iter, two)

/-- [ogive::signer::add_times]: loop body 2:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop_body]
def _root_.ogive.signer.add_times_loop1.body
  (weight : Std.I32) (x : rime.parts.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (two : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done two)
  | some l =>
    let two1 ←
      signer.add_times_loop1_loop0 { start := 0#usize, «end» := 256#usize }
        weight x two l
    ok (cont (iter1, two1))

/-- [ogive::signer::add_times]: loop 2:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop]
def _root_.ogive.signer.add_times_loop1
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I32)
  (x : rime.parts.Vector) (two : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, two1) => signer.add_times_loop1.body weight x iter1 two1)
    (iter, two)

/-- [ogive::signer::add_times]:
    Source: 'ogive/src/signer.rs' -/
def _root_.ogive.signer.add_times
  (weight : Std.I32) (x : rime.parts.Vector) (sum : rime.parts.Vector) :
  Result rime.parts.Vector
  := do
  let ((one, two), parts_back) ← rime.parts.Vector.parts sum
  let i := Slice.len one
  let one1 ←
    signer.add_times_loop0 { start := 0#usize, «end» := i } weight x one
  let i1 := Slice.len two
  let two1 ←
    signer.add_times_loop1 { start := 0#usize, «end» := i1 } weight x two
  ok (parts_back (one1, two1))

/-- [ogive::signer::{ogive::signer::Signer}::triple]: loop body 0:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop_body]
def _root_.ogive.signer.Signer.triple_loop.body
  (v : alloc.vec.Vec Std.U16) (v1 : alloc.vec.Vec rime.parts.Vector)
  (s : Std.U16) (m : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (x : rime.parts.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rime.parts.Vector)
    rime.parts.Vector)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v a
    let i1 ← sets.only m
    if i = i1
    then
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          rime.parts.Vector) v1 a
      let x1 ← signer.add_times 3#i32 v2 x
      ok (cont (iter1, x1))
    else
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v a
      let i3 ← lift (i2 &&& s)
      if i3 = 0#u16
      then
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            rime.parts.Vector) v1 a
        let x1 ← signer.add_times 1#i32 v2 x
        ok (cont (iter1, x1))
      else ok (cont (iter1, x))

/-- [ogive::signer::{ogive::signer::Signer}::triple]: loop 0:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop]
def _root_.ogive.signer.Signer.triple_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec rime.parts.Vector) (s : Std.U16) (m : Std.U16)
  (x : rime.parts.Vector) :
  Result rime.parts.Vector
  := do
  loop
    (fun (iter1, x1) => signer.Signer.triple_loop.body v v1 s m iter1 x1)
    (iter, x)

/-- [ogive::signer::{ogive::signer::Signer}::triple]:
    Source: 'ogive/src/signer.rs' -/
def _root_.ogive.signer.Signer.triple
  (self : signer.Signer) (s : Std.U16) (m : Std.U16) :
  Result rime.parts.Vector
  := do
  let x ← rime.parts.Vector.zero 65#u8
  let i := alloc.vec.Vec.len self.held
  signer.Signer.triple_loop { start := 0#usize, «end» := i } self.held
    self.pieces s m x

/-- [ogive::signer::{ogive::signer::Signer}::common]: loop body 0:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop_body]
def _root_.ogive.signer.Signer.common_loop.body
  (v : alloc.vec.Vec Std.U16) (s : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (x : frame.Framed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × frame.Framed) frame.Framed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v a
    let i1 ← lift (i &&& s)
    if i1 = 0#u16
    then
      let i2 ← 32#usize * a
      let i3 ← 32#usize * a
      let i4 ← i3 + 32#usize
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          w { start := i2, «end» := i4 }
      let x1 ← frame.Framed.part x s1
      ok (cont (iter1, w, x1))
    else ok (cont (iter1, w, x))

/-- [ogive::signer::{ogive::signer::Signer}::common]: loop 0:
    Source: 'ogive/src/signer.rs' -/
@[rust_loop]
def _root_.ogive.signer.Signer.common_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (s : Std.U16) (x : frame.Framed) :
  Result frame.Framed
  := do
  loop
    (fun (iter1, w1, x1) => signer.Signer.common_loop.body v s iter1 w1 x1)
    (iter, w, x)

/-- [ogive::signer::{ogive::signer::Signer}::common]:
    Source: 'ogive/src/signer.rs' -/
def _root_.ogive.signer.Signer.common
  (self : signer.Signer) (pid : Array Std.U8 64#usize) (s : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 111#u8, 110#u8 ]))
  let f ← frame.h self.g.terms.form s1
  let s2 ← lift (Array.to_slice pid)
  let x ← frame.Framed.part f s2
  let i := alloc.vec.Vec.len self.held
  let x1 ←
    signer.Signer.common_loop { start := 0#usize, «end» := i } self.held
      self.seeds s x
  frame.Framed.secret 32#usize x1

/-- [ogive::signer::{ogive::signer::Signer}::group]:
    Source: 'ogive/src/signer.rs' -/
def _root_.ogive.signer.Signer.group (self : signer.Signer) : Result group.Group := do
  ok self.g

/-- [ogive::signer::{ogive::signer::Signer}::party]:
    Source: 'ogive/src/signer.rs' -/
def _root_.ogive.signer.Signer.party (self : signer.Signer) : Result Std.U16 := do
  ok self.i

end ogive
