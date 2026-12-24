-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.EngineSmall
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::ext::HOLES]
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.ext.HOLES : Std.U64 := 1229782938247303441#u64

/-- [pingo::engine::ext::LEAVES]
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.ext.LEAVES : Std.Usize := 27#usize

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::decode]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.decode_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← i % 4#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 4#usize
    let i7 ← Array.index_usize out i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update out i6 i8
    ok (cont (iter1, a))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::decode]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.decode_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.ext.Ext.decode_loop.body b iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::decode]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.decode (b : Slice Std.U8) : Result engine.ext.Ext := do
  let out := Array.repeat 8#usize 0#u32
  let out1 ←
    engine.ext.Ext.decode_loop { start := 0#usize, «end» := 32#usize } b out
  ok out1

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::double]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.double (self : engine.ext.Ext) : Result engine.ext.Ext := do
  let i ← Array.index_usize self 7#usize
  let i1 ← Array.index_usize self 0#usize
  let i2 ← Array.index_usize self 7#usize
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← Array.index_usize self 1#usize
  let i5 ← Array.index_usize self 2#usize
  let i6 ← Array.index_usize self 7#usize
  let i7 ← lift (i5 ^^^ i6)
  let i8 ← Array.index_usize self 3#usize
  let i9 ← Array.index_usize self 7#usize
  let i10 ← lift (i8 ^^^ i9)
  let i11 ← Array.index_usize self 4#usize
  let i12 ← Array.index_usize self 5#usize
  let i13 ← Array.index_usize self 6#usize
  ok (Array.make 8#usize [ i, i3, i4, i7, i10, i11, i12, i13 ])

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::plus]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (b : engine.ext.Ext)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext ×
    (Array Std.U32 8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize b c
    let i1 ← Array.index_usize out c
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update out c i2
    ok (cont (iter1, b, a))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::plus]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.plus_loop
  (iter : core.ops.range.Range Std.Usize) (b : engine.ext.Ext)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) => engine.ext.Ext.plus_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::plus]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.plus
  (self : engine.ext.Ext) (b : engine.ext.Ext) : Result engine.ext.Ext := do
  let out ←
    engine.ext.Ext.plus_loop { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::ZERO]
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.ext.Ext.ZERO : engine.ext.Ext :=
  let a := Array.repeat 8#usize 0#u32
  a

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::scale]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.scale_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.I32) (out : engine.ext.Ext)
  (x : engine.ext.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × engine.ext.Ext ×
    engine.ext.Ext) engine.ext.Ext)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← a >>> c
    let i1 ← lift (i &&& 1#u8)
    let out1 ← if i1 = 1#u8
               then engine.ext.Ext.plus out x
               else ok out
    let x1 ← engine.ext.Ext.double x
    ok (cont (iter1, out1, x1))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::scale]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.scale_loop
  (iter : core.ops.range.Range Std.I32) (a : Std.U8) (out : engine.ext.Ext)
  (x : engine.ext.Ext) :
  Result engine.ext.Ext
  := do
  loop
    (fun (iter1, out1, x1) => engine.ext.Ext.scale_loop.body a iter1 out1 x1)
    (iter, out, x)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::scale]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[reducible]
def _root_.pingo.engine.ext.Ext.scale
  (self : engine.ext.Ext) (a : Std.U8) : Result engine.ext.Ext := do
  engine.ext.Ext.scale_loop { start := 0#i32, «end» := 8#i32 } a
    engine.ext.Ext.ZERO self

/-- [pingo::engine::ext::{impl core::clone::Clone for pingo::engine::ext::Ext}::clone]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.Insts.CoreCloneClone.clone
  (self : engine.ext.Ext) : Result engine.ext.Ext := do
  ok self

/-- Trait implementation: [pingo::engine::ext::{impl core::clone::Clone for pingo::engine::ext::Ext}]
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[reducible]
def _root_.pingo.engine.ext.Ext.Insts.CoreCloneClone : core.clone.Clone engine.ext.Ext := {
  clone := engine.ext.Ext.Insts.CoreCloneClone.clone
}

/-- [pingo::engine::ext::lower]: loop body 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.lower_loop0_loop0.body
  {N : Std.Usize} (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 N) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    N) 15#usize)) (Array (Array Std.U64 N) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    let a ← Array.index_usize p c
    let i ← Array.index_usize a k
    let i1 ← c - 8#usize
    let a1 ← Array.index_usize p i1
    let i2 ← Array.index_usize a1 k
    let i3 ← lift (i2 ^^^ i)
    let (a2, index_mut_back) ← Array.index_mut_usize p i1
    let a3 ← Array.update a2 k i3
    let p1 := index_mut_back a3
    let a4 ← Array.index_usize p1 c
    let i4 ← Array.index_usize a4 k
    let i5 ← c - 7#usize
    let a5 ← Array.index_usize p1 i5
    let i6 ← Array.index_usize a5 k
    let i7 ← lift (i6 ^^^ i4)
    let (a6, index_mut_back1) ← Array.index_mut_usize p1 i5
    let a7 ← Array.update a6 k i7
    let p2 := index_mut_back1 a7
    let a8 ← Array.index_usize p2 c
    let i8 ← Array.index_usize a8 k
    let i9 ← c - 5#usize
    let a9 ← Array.index_usize p2 i9
    let i10 ← Array.index_usize a9 k
    let i11 ← lift (i10 ^^^ i8)
    let (a10, index_mut_back2) ← Array.index_mut_usize p2 i9
    let a11 ← Array.update a10 k i11
    let p3 := index_mut_back2 a11
    let a12 ← Array.index_usize p3 c
    let i12 ← Array.index_usize a12 k
    let i13 ← c - 4#usize
    let a13 ← Array.index_usize p3 i13
    let i14 ← Array.index_usize a13 k
    let i15 ← lift (i14 ^^^ i12)
    let (a14, index_mut_back3) ← Array.index_mut_usize p3 i13
    let a15 ← Array.update a14 k i15
    let a16 := index_mut_back3 a15
    ok (cont (iter1, a16))

/-- [pingo::engine::ext::lower]: loop 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.lower_loop0_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 N) 15#usize) (c : Std.Usize) :
  Result (Array (Array Std.U64 N) 15#usize)
  := do
  loop
    (fun (iter1, p1) => engine.ext.lower_loop0_loop0.body c iter1 p1)
    (iter, p)

/-- [pingo::engine::ext::lower]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.lower_loop0.body
  {N : Std.Usize}
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (p : Array (Array Std.U64 N) 15#usize) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (Array (Array Std.U64 N) 15#usize)) (Array (Array Std.U64 N)
    15#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done p)
  | some c =>
    let p1 ← engine.ext.lower_loop0_loop0 { start := 0#usize, «end» := N } p c
    ok (cont (iter1, p1))

/-- [pingo::engine::ext::lower]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.lower_loop0
  {N : Std.Usize}
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (p : Array (Array Std.U64 N) 15#usize) :
  Result (Array (Array Std.U64 N) 15#usize)
  := do
  loop
    (fun (iter1, p1) => engine.ext.lower_loop0.body iter1 p1)
    (iter, p)

/-- [pingo::engine::ext::lower]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.lower
  {N : Std.Usize} (p : Array (Array Std.U64 N) 15#usize) :
  Result (Array (Array Std.U64 N) 15#usize)
  := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 8#usize, «end» := 15#usize }
  engine.ext.lower_loop0 iter p

/-- [pingo::engine::ext::join]: loop body 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.join_loop0_loop0.body
  {N : Std.Usize} (p : Slice (Array Std.U64 N)) («at» : Std.Usize)
  (h : Std.Usize) («to» : Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array Std.U64 N)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    N))) (Slice (Array Std.U64 N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i1 ← «at» + i
    let a ← Slice.index_usize p i1
    let low ← Array.index_usize a k
    let i2 ← «at» + n
    let i3 ← i2 + i
    let a1 ← Slice.index_usize p i3
    let high ← Array.index_usize a1 k
    let i4 ← 2#usize * n
    let i5 ← «at» + i4
    let i6 ← i5 + i
    let a2 ← Slice.index_usize p i6
    let middle ← Array.index_usize a2 k
    let i7 ← «to» + i
    let a3 ← Slice.index_usize out i7
    let i8 ← Array.index_usize a3 k
    let i9 ← lift (i8 ^^^ low)
    let (a4, index_mut_back) ← Slice.index_mut_usize out i7
    let a5 ← Array.update a4 k i9
    let i10 ← lift (middle ^^^ low)
    let i11 ← lift (i10 ^^^ high)
    let i12 ← «to» + h
    let i13 ← i12 + i
    let out1 := index_mut_back a5
    let a6 ← Slice.index_usize out1 i13
    let i14 ← Array.index_usize a6 k
    let i15 ← lift (i14 ^^^ i11)
    let (a7, index_mut_back1) ← Slice.index_mut_usize out1 i13
    let a8 ← Array.update a7 k i15
    let i16 ← 2#usize * h
    let i17 ← «to» + i16
    let i18 ← i17 + i
    let out2 := index_mut_back1 a8
    let a9 ← Slice.index_usize out2 i18
    let i19 ← Array.index_usize a9 k
    let i20 ← lift (i19 ^^^ high)
    let (a10, index_mut_back2) ← Slice.index_mut_usize out2 i18
    let a11 ← Array.update a10 k i20
    let s := index_mut_back2 a11
    ok (cont (iter1, s))

/-- [pingo::engine::ext::join]: loop 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.join_loop0_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (p : Slice (Array Std.U64 N)) («at» : Std.Usize) (h : Std.Usize)
  (out : Slice (Array Std.U64 N)) («to» : Std.Usize) (n : Std.Usize)
  (i : Std.Usize) :
  Result (Slice (Array Std.U64 N))
  := do
  loop
    (fun (iter1, out1) => engine.ext.join_loop0_loop0.body p «at» h «to» n i
      iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::join]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.join_loop0.body
  {N : Std.Usize} (p : Slice (Array Std.U64 N)) («at» : Std.Usize)
  (h : Std.Usize) («to» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array Std.U64 N)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    N))) (Slice (Array Std.U64 N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      engine.ext.join_loop0_loop0 { start := 0#usize, «end» := N } p «at» h out
        «to» n i
    ok (cont (iter1, out1))

/-- [pingo::engine::ext::join]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.join_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (p : Slice (Array Std.U64 N)) («at» : Std.Usize) (h : Std.Usize)
  (out : Slice (Array Std.U64 N)) («to» : Std.Usize) (n : Std.Usize) :
  Result (Slice (Array Std.U64 N))
  := do
  loop
    (fun (iter1, out1) => engine.ext.join_loop0.body p «at» h «to» n iter1
      out1)
    (iter, out)

/-- [pingo::engine::ext::join]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.join
  {N : Std.Usize} (p : Slice (Array Std.U64 N)) («at» : Std.Usize)
  (h : Std.Usize) (out : Slice (Array Std.U64 N)) («to» : Std.Usize) :
  Result (Slice (Array Std.U64 N))
  := do
  let i ← 2#usize * h
  let n ← i - 1#usize
  engine.ext.join_loop0 { start := 0#usize, «end» := n } p «at» h out «to» n

/-- [pingo::engine::ext::gather]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.gather_loop0.body
  {N : Std.Usize} (p : Array (Array Std.U64 N) 27#usize)
  (iter : core.ops.range.Range Std.Usize)
  (three : Array (Array Std.U64 N) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    N) 27#usize)) (Array (Array Std.U64 N) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done three)
  | some g =>
    let s ← lift (Array.to_slice p)
    let i ← 3#usize * g
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut three)
    let i1 ← 3#usize * g
    let s2 ← engine.ext.join s i 1#usize s1 i1
    let three1 := to_slice_mut_back s2
    ok (cont (iter1, three1))

/-- [pingo::engine::ext::gather]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.gather_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 N) 27#usize)
  (three : Array (Array Std.U64 N) 27#usize) :
  Result (Array (Array Std.U64 N) 27#usize)
  := do
  loop
    (fun (iter1, three1) => engine.ext.gather_loop0.body p iter1 three1)
    (iter, three)

/-- [pingo::engine::ext::gather]: loop body 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.gather_loop1.body
  {N : Std.Usize} (three : Array (Array Std.U64 N) 27#usize)
  (iter : core.ops.range.Range Std.Usize)
  (seven : Array (Array Std.U64 N) 21#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    N) 21#usize)) (Array (Array Std.U64 N) 21#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seven)
  | some g =>
    let s ← lift (Array.to_slice three)
    let i ← 9#usize * g
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut seven)
    let i1 ← 7#usize * g
    let s2 ← engine.ext.join s i 2#usize s1 i1
    let seven1 := to_slice_mut_back s2
    ok (cont (iter1, seven1))

/-- [pingo::engine::ext::gather]: loop 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.gather_loop1
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (three : Array (Array Std.U64 N) 27#usize)
  (seven : Array (Array Std.U64 N) 21#usize) :
  Result (Array (Array Std.U64 N) 21#usize)
  := do
  loop
    (fun (iter1, seven1) => engine.ext.gather_loop1.body three iter1 seven1)
    (iter, seven)

/-- [pingo::engine::ext::gather]: loop body 4:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.gather_loop2_loop0_loop0.body
  {N : Std.Usize} (all : Array (Array Std.U64 N) 15#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (next : Array (Array Std.U64 N) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    N) 15#usize)) (Array (Array Std.U64 N) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some k =>
    let a ← Array.index_usize all c
    let i ← Array.index_usize a k
    let high ← i >>> 32#i32
    let a1 ← Array.index_usize all c
    let i1 ← Array.index_usize a1 k
    let i2 ← lift (i1 &&& 4294967295#u64)
    let i3 ← high <<< 3#i32
    let i4 ← lift (i2 ^^^ i3)
    let a2 ← Array.index_usize next c
    let i5 ← Array.index_usize a2 k
    let i6 ← lift (i5 ^^^ i4)
    let (a3, index_mut_back) ← Array.index_mut_usize next c
    let a4 ← Array.update a3 k i6
    let i7 ← high <<< 1#i32
    let i8 ← c + 1#usize
    let next1 := index_mut_back a4
    let a5 ← Array.index_usize next1 i8
    let i9 ← Array.index_usize a5 k
    let i10 ← lift (i9 ^^^ i7)
    let (a6, index_mut_back1) ← Array.index_mut_usize next1 i8
    let a7 ← Array.update a6 k i10
    let i11 ← c + 2#usize
    let next2 := index_mut_back1 a7
    let a8 ← Array.index_usize next2 i11
    let i12 ← Array.index_usize a8 k
    let i13 ← lift (i12 ^^^ high)
    let (a9, index_mut_back2) ← Array.index_mut_usize next2 i11
    let a10 ← Array.update a9 k i13
    let a11 := index_mut_back2 a10
    ok (cont (iter1, a11))

/-- [pingo::engine::ext::gather]: loop 4:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.gather_loop2_loop0_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (all : Array (Array Std.U64 N) 15#usize)
  (next : Array (Array Std.U64 N) 15#usize) (c : Std.Usize) :
  Result (Array (Array Std.U64 N) 15#usize)
  := do
  loop
    (fun (iter1, next1) => engine.ext.gather_loop2_loop0_loop0.body all c iter1
      next1)
    (iter, next)

/-- [pingo::engine::ext::gather]: loop body 3:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.gather_loop2_loop0.body
  {N : Std.Usize} (all : Array (Array Std.U64 N) 15#usize)
  (iter : core.ops.range.Range Std.Usize)
  (next : Array (Array Std.U64 N) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    N) 15#usize)) (Array (Array Std.U64 N) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some c =>
    let next1 ←
      engine.ext.gather_loop2_loop0_loop0 { start := 0#usize, «end» := N } all
        next c
    ok (cont (iter1, next1))

/-- [pingo::engine::ext::gather]: loop 3:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.gather_loop2_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (all : Array (Array Std.U64 N) 15#usize)
  (next : Array (Array Std.U64 N) 15#usize) :
  Result (Array (Array Std.U64 N) 15#usize)
  := do
  loop
    (fun (iter1, next1) => engine.ext.gather_loop2_loop0.body all iter1 next1)
    (iter, next)

/-- [pingo::engine::ext::gather]: loop body 2:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.gather_loop2.body
  {N : Std.Usize} (iter : core.ops.range.Range Std.I32)
  (all : Array (Array Std.U64 N) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array (Array Std.U64
    N) 15#usize)) (Array (Array Std.U64 N) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done all)
  | some _ =>
    let a := Array.repeat N 0#u64
    let next := Array.repeat 15#usize a
    let next1 ←
      engine.ext.gather_loop2_loop0 { start := 0#usize, «end» := 8#usize } all
        next
    let next2 ← engine.ext.lower next1
    ok (cont (iter1, next2))

/-- [pingo::engine::ext::gather]: loop 2:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.gather_loop2
  {N : Std.Usize} (iter : core.ops.range.Range Std.I32)
  (all : Array (Array Std.U64 N) 15#usize) :
  Result (Array (Array Std.U64 N) 15#usize)
  := do
  loop
    (fun (iter1, all1) => engine.ext.gather_loop2.body iter1 all1)
    (iter, all)

/-- [pingo::engine::ext::gather]: loop body 6:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.gather_loop3_loop0.body
  {N : Std.Usize} (all : Array (Array Std.U64 N) 15#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 N) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    N) 8#usize)) (Array (Array Std.U32 N) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ← Array.index_usize all c
    let i ← Array.index_usize a k
    let (a1, index_mut_back) ← Array.index_mut_usize out c
    let i1 ← lift (UScalar.cast .U32 i)
    let a2 ← Array.update a1 k i1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [pingo::engine::ext::gather]: loop 6:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.gather_loop3_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (all : Array (Array Std.U64 N) 15#usize)
  (out : Array (Array Std.U32 N) 8#usize) (c : Std.Usize) :
  Result (Array (Array Std.U32 N) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.ext.gather_loop3_loop0.body all c iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::gather]: loop body 5:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.gather_loop3.body
  {N : Std.Usize} (all : Array (Array Std.U64 N) 15#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 N) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    N) 8#usize)) (Array (Array Std.U32 N) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      engine.ext.gather_loop3_loop0 { start := 0#usize, «end» := N } all out c
    ok (cont (iter1, out1))

/-- [pingo::engine::ext::gather]: loop 5:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.gather_loop3
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (all : Array (Array Std.U64 N) 15#usize)
  (out : Array (Array Std.U32 N) 8#usize) :
  Result (Array (Array Std.U32 N) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.ext.gather_loop3.body all iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::gather]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.gather
  {N : Std.Usize} (p : Array (Array Std.U64 N) 27#usize) :
  Result (Array (Array Std.U32 N) 8#usize)
  := do
  let a := Array.repeat N 0#u64
  let three := Array.repeat 27#usize a
  let a1 := Array.repeat N 0#u64
  let seven := Array.repeat 21#usize a1
  let a2 := Array.repeat N 0#u64
  let all := Array.repeat 15#usize a2
  let three1 ←
    engine.ext.gather_loop0 { start := 0#usize, «end» := 9#usize } p three
  let seven1 ←
    engine.ext.gather_loop1 { start := 0#usize, «end» := 3#usize } three1 seven
  let s ← lift (Array.to_slice seven1)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut all)
  let s2 ← engine.ext.join s 0#usize 4#usize s1 0#usize
  let all1 := to_slice_mut_back s2
  let all2 ← engine.ext.lower all1
  let all3 ← engine.ext.gather_loop2 { start := 0#i32, «end» := 2#i32 } all2
  let a3 := Array.repeat N 0#u32
  let out := Array.repeat 8#usize a3
  engine.ext.gather_loop3 { start := 0#usize, «end» := 8#usize } all3 out

/-- [pingo::engine::ext::leaf]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.leaf (l : Std.Usize) : Result Std.U8 := do
  let i ← l / 9#usize
  let i1 ← Array.index_usize (Array.make 3#usize [ 15#u8, 240#u8, 255#u8 ]) i
  let i2 ← l / 3#usize
  let i3 ← i2 % 3#usize
  let i4 ← Array.index_usize (Array.make 3#usize [ 51#u8, 204#u8, 255#u8 ]) i3
  let i5 ← lift (i1 &&& i4)
  let i6 ← l % 3#usize
  let i7 ← Array.index_usize (Array.make 3#usize [ 85#u8, 170#u8, 255#u8 ]) i6
  ok (i5 &&& i7)

/-- [pingo::engine::ext::expand]: loop body 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.expand_loop0_loop0.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (x : engine.ext.Ext)
  (out : Array Std.U32 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext ×
    (Array Std.U32 27#usize)) (engine.ext.Ext × (Array Std.U32 27#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, out))
  | some c =>
    let i ← engine.ext.leaf l
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u8)
    if i2 = 1#u8
    then
      let i3 ← Array.index_usize x c
      let i4 ← Array.index_usize out l
      let i5 ← lift (i4 ^^^ i3)
      let a ← Array.update out l i5
      ok (cont (iter1, x, a))
    else ok (cont (iter1, x, out))

/-- [pingo::engine::ext::expand]: loop 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.expand_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : engine.ext.Ext)
  (out : Array Std.U32 27#usize) (l : Std.Usize) :
  Result (engine.ext.Ext × (Array Std.U32 27#usize))
  := do
  loop
    (fun (iter1, x1, out1) => engine.ext.expand_loop0_loop0.body l iter1 x1
      out1)
    (iter, x, out)

/-- [pingo::engine::ext::expand]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.expand_loop0.body
  (iter : core.ops.range.Range Std.Usize) (x : engine.ext.Ext)
  (out : Array Std.U32 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext ×
    (Array Std.U32 27#usize)) (Array Std.U32 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (x1, out1) ←
      engine.ext.expand_loop0_loop0 { start := 0#usize, «end» := 8#usize } x
        out l
    ok (cont (iter1, x1, out1))

/-- [pingo::engine::ext::expand]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.expand_loop0
  (iter : core.ops.range.Range Std.Usize) (x : engine.ext.Ext)
  (out : Array Std.U32 27#usize) :
  Result (Array Std.U32 27#usize)
  := do
  loop
    (fun (iter1, x1, out1) => engine.ext.expand_loop0.body iter1 x1 out1)
    (iter, x, out)

/-- [pingo::engine::ext::expand]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.expand
  (x : engine.ext.Ext) : Result (Array Std.U32 27#usize) := do
  let out := Array.repeat 27#usize 0#u32
  engine.ext.expand_loop0 { start := 0#usize, «end» := engine.ext.LEAVES } x
    out

/-- [pingo::engine::ext::{impl zeroize::Zeroize for pingo::engine::ext::Ext}::zeroize]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.Insts.ZeroizeZeroize.zeroize
  (self : engine.ext.Ext) : Result engine.ext.Ext := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::of_planes]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.of_planes
  (p : Array (Array Std.U32 1#usize) 8#usize) : Result engine.ext.Ext := do
  let a ← Array.index_usize p 0#usize
  let i ← Array.index_usize a 0#usize
  let a1 ← Array.index_usize p 1#usize
  let i1 ← Array.index_usize a1 0#usize
  let a2 ← Array.index_usize p 2#usize
  let i2 ← Array.index_usize a2 0#usize
  let a3 ← Array.index_usize p 3#usize
  let i3 ← Array.index_usize a3 0#usize
  let a4 ← Array.index_usize p 4#usize
  let i4 ← Array.index_usize a4 0#usize
  let a5 ← Array.index_usize p 5#usize
  let i5 ← Array.index_usize a5 0#usize
  let a6 ← Array.index_usize p 6#usize
  let i6 ← Array.index_usize a6 0#usize
  let a7 ← Array.index_usize p 7#usize
  let i7 ← Array.index_usize a7 0#usize
  ok (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ])

/-- [pingo::engine::ext::clmul]: loop body 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.clmul_loop0_loop0.body
  (x : Std.U32) (y : Std.U32) (r : Std.I32)
  (iter : core.ops.range.Range Std.I32) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 x)
    let i2 ← engine.ext.HOLES <<< i
    let a ← lift (i1 &&& i2)
    let i3 ← lift (UScalar.cast .U64 y)
    let i4 ← r + 4#i32
    let i5 ← i4 - i
    let i6 ← i5 % 4#i32
    let i7 ← engine.ext.HOLES <<< i6
    let b ← lift (i3 &&& i7)
    let i8 ← lift (core.num.U64.wrapping_mul a b)
    let sum1 ← lift (sum ^^^ i8)
    ok (cont (iter1, sum1))

/-- [pingo::engine::ext::clmul]: loop 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.clmul_loop0_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U32) (y : Std.U32)
  (r : Std.I32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => engine.ext.clmul_loop0_loop0.body x y r iter1 sum1)
    (iter, sum)

/-- [pingo::engine::ext::clmul]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.clmul_loop0.body
  (x : Std.U32) (y : Std.U32) (iter : core.ops.range.Range Std.I32)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some r =>
    let sum ←
      engine.ext.clmul_loop0_loop0 { start := 0#i32, «end» := 4#i32 } x y r
        0#u64
    let i ← engine.ext.HOLES <<< r
    let i1 ← lift (sum &&& i)
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [pingo::engine::ext::clmul]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.clmul_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U32) (y : Std.U32)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => engine.ext.clmul_loop0.body x y iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::clmul]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[reducible]
def _root_.pingo.engine.ext.clmul (x : Std.U32) (y : Std.U32) : Result Std.U64 := do
  engine.ext.clmul_loop0 { start := 0#i32, «end» := 4#i32 } x y 0#u64

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::times]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.times_loop.body
  (x : Array Std.U32 27#usize) (y : Array Std.U32 27#usize)
  (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array Std.U64 1#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    1#usize) 27#usize)) (Array (Array Std.U64 1#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some l =>
    let i ← Array.index_usize x l
    let i1 ← Array.index_usize y l
    let i2 ← engine.ext.clmul i i1
    let (a, index_mut_back) ← Array.index_mut_usize p l
    let a1 ← Array.update a 0#usize i2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::times]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.times_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 27#usize)
  (y : Array Std.U32 27#usize) (p : Array (Array Std.U64 1#usize) 27#usize) :
  Result (Array (Array Std.U64 1#usize) 27#usize)
  := do
  loop
    (fun (iter1, p1) => engine.ext.Ext.times_loop.body x y iter1 p1)
    (iter, p)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::times]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.times
  (self : engine.ext.Ext) (b : engine.ext.Ext) : Result engine.ext.Ext := do
  let x ← engine.ext.expand self
  let y ← engine.ext.expand b
  let a := Array.repeat 1#usize 0#u64
  let p := Array.repeat 27#usize a
  let p1 ←
    engine.ext.Ext.times_loop { start := 0#usize, «end» := engine.ext.LEAVES }
      x y p
  let a1 ← engine.ext.gather p1
  engine.ext.Ext.of_planes a1

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::small]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.small_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← a >>> c
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← lift (i1 &&& 1#u32)
    let a1 ← Array.update out c i2
    ok (cont (iter1, a1))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::small]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.small_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.ext.Ext.small_loop.body a iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::small]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.small (a : Std.U8) : Result engine.ext.Ext := do
  let out := Array.repeat 8#usize 0#u32
  let out1 ←
    engine.ext.Ext.small_loop { start := 0#usize, «end» := 8#usize } a out
  ok out1

/-- [pingo::engine::ext::basis]: loop body 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.basis_loop0_loop0.body
  («at» : engine.ext.Ext) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : engine.ext.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext)
    engine.ext.Ext)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some m =>
    if m != i
    then
      let i1 ← lift (UScalar.cast .U8 m)
      let e ← engine.ext.Ext.small i1
      let e1 ← engine.ext.Ext.plus «at» e
      let e2 ← engine.ext.Ext.times w e1
      let i2 ← lift (i ^^^ m)
      let i3 ← lift (UScalar.cast .U8 i2)
      let i4 ← engine.small.inverse i3
      let w1 ← engine.ext.Ext.scale e2 i4
      ok (cont (iter1, w1))
    else ok (cont (iter1, w))

/-- [pingo::engine::ext::basis]: loop 1:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.basis_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : engine.ext.Ext)
  (i : Std.Usize) (w : engine.ext.Ext) :
  Result engine.ext.Ext
  := do
  loop
    (fun (iter1, w1) => engine.ext.basis_loop0_loop0.body «at» i iter1 w1)
    (iter, w)

/-- [pingo::engine::ext::basis]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.basis_loop0.body
  (n : Std.Usize) («at» : engine.ext.Ext)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec engine.ext.Ext)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.ext.Ext)) (alloc.vec.Vec engine.ext.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let w ← engine.ext.Ext.small 1#u8
    let w1 ←
      engine.ext.basis_loop0_loop0 { start := 0#usize, «end» := n } «at» i w
    let out1 ← alloc.vec.Vec.push out w1
    ok (cont (iter1, out1))

/-- [pingo::engine::ext::basis]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.basis_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  («at» : engine.ext.Ext) (out : alloc.vec.Vec engine.ext.Ext) :
  Result (alloc.vec.Vec engine.ext.Ext)
  := do
  loop
    (fun (iter1, out1) => engine.ext.basis_loop0.body n «at» iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::basis]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.basis
  (n : Std.Usize) («at» : engine.ext.Ext) :
  Result (alloc.vec.Vec engine.ext.Ext)
  := do
  let out := alloc.vec.Vec.with_capacity engine.ext.Ext n
  engine.ext.basis_loop0 { start := 0#usize, «end» := n } n «at» out

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::of_words]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.of_words_loop.body
  (w : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 2#usize
    let i1 ← Slice.index_usize w i
    let i2 ← c % 2#usize
    let i3 ← 32#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let a ← Array.update out c i5
    ok (cont (iter1, a))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::of_words]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.of_words_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.ext.Ext.of_words_loop.body w iter1 out1)
    (iter, out)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::of_words]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.of_words (w : Slice Std.U64) : Result engine.ext.Ext := do
  let out := Array.repeat 8#usize 0#u32
  let out1 ←
    engine.ext.Ext.of_words_loop { start := 0#usize, «end» := 8#usize } w out
  ok out1

/-- [pingo::engine::ext::{impl core::cmp::PartialEq<pingo::engine::ext::Ext> for pingo::engine::ext::Ext}::eq]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
def _root_.pingo.engine.ext.Ext.Insts.CoreCmpPartialEqExt.eq
  (self : engine.ext.Ext) (other : engine.ext.Ext) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self other

/-- Trait implementation: [pingo::engine::ext::{impl zeroize::Zeroize for pingo::engine::ext::Ext}]
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[reducible]
def _root_.pingo.engine.ext.Ext.Insts.ZeroizeZeroize : zeroize.Zeroize engine.ext.Ext := {
  zeroize := engine.ext.Ext.Insts.ZeroizeZeroize.zeroize
}

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::encode]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.encode_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : engine.ext.Ext)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize self c
    let a ← lift (core.num.U32.to_le_bytes i)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, self, out1))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::encode]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.encode_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.ext.Ext)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, self1, out1) => engine.ext.Ext.encode_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::encode]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[reducible]
def _root_.pingo.engine.ext.Ext.encode
  (self : engine.ext.Ext) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  engine.ext.Ext.encode_loop { start := 0#usize, «end» := 8#usize } self out

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::is_node]: loop body 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.ext.Ext.is_node_loop.body
  (self : engine.ext.Ext) (iter : core.ops.range.Range Std.U8) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done found)
  | some i =>
    let e ← engine.ext.Ext.small i
    let b ← engine.ext.Ext.Insts.CoreCmpPartialEqExt.eq self e
    ok (cont (iter1, found || b))

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::is_node]: loop 0:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[rust_loop]
def _root_.pingo.engine.ext.Ext.is_node_loop
  (iter : core.ops.range.Range Std.U8) (self : engine.ext.Ext) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => engine.ext.Ext.is_node_loop.body self iter1 found1)
    (iter, found)

/-- [pingo::engine::ext::{pingo::engine::ext::Ext}::is_node]:
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[reducible]
def _root_.pingo.engine.ext.Ext.is_node (self : engine.ext.Ext) : Result Bool := do
  engine.ext.Ext.is_node_loop { start := 0#u8, «end» := 15#u8 } self false

end pingo
