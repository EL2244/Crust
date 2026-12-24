-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Circuit
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Pool
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SharedMul
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::wires::{ogive::wires::Wires}::new]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.new
  (program : circuit.Program) («at» : Std.Usize) (kits : Std.Usize)
  (links : Slice link.Link) :
  Result wires.Wires
  := do
  let w ← kits / 8#usize
  let random ← program.fresh * w
  let i := alloc.vec.Vec.len program.gates
  let gates ← i * w
  let i1 ← «at» + 2#usize
  let i2 ← i1 % 3#usize
  let i3 ← 2#usize * w
  let i4 := alloc.vec.Vec.len program.ops
  let i5 ← i3 * i4
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i5
  let w1 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let l ← Slice.index_usize links 0#usize
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 98#u8, 105#u8, 116#u8
        ]))
  let f ← link.Link.stream l s
  let w2 ← frame.Framed.stream f random
  let l1 ← Slice.index_usize links 1#usize
  let s1 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 98#u8, 105#u8, 116#u8
        ]))
  let f1 ← link.Link.stream l1 s1
  let w3 ← frame.Framed.stream f1 random
  let l2 ← Slice.index_usize links 0#usize
  let s2 ←
    lift (Array.to_slice
      (Array.make 10#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 98#u8, 108#u8, 105#u8, 110#u8,
        100#u8
        ]))
  let f2 ← link.Link.stream l2 s2
  let w4 ← frame.Framed.stream f2 gates
  let l3 ← Slice.index_usize links 1#usize
  let s3 ←
    lift (Array.to_slice
      (Array.make 10#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 98#u8, 108#u8, 105#u8, 110#u8,
        100#u8
        ]))
  let f3 ← link.Link.stream l3 s3
  let w5 ← frame.Framed.stream f3 gates
  ok
    {
      program,
      groups := (Array.make 2#usize [ «at», i2 ]),
      w,
      values := w1,
      fresh := (Array.make 2#usize [ w2, w3 ]),
      blinds := (Array.make 2#usize [ w4, w5 ])
    }

/-- [ogive::wires::{ogive::wires::Wires}::at]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.at
  (self : wires.Wires) (wire : Std.Usize) (side : Std.Usize) :
  Result Std.Usize
  := do
  let i ← 2#usize * wire
  let i1 ← i + side
  i1 * self.w

/-- [ogive::wires::{ogive::wires::Wires}::keep]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.keep_loop.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (w : Std.Usize) (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (layer : Std.Usize)
  (side : Std.Usize) (bits : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : wipe.Wiped (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × Std.Usize) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some t =>
    let wire ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        t
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        wire
    if i2 = layer
    then
      let «to» ←
        wires.Wires.at
          {
            program :=
              {
                ops := v,
                layer := v1,
                fresh := i,
                layers := i1,
                gates := v2,
                masks := v3,
                verdicts := v4,
                none := v5
              },
            groups := a,
            w,
            values := w1,
            fresh := a1,
            blinds := a2
          } wire side
      let i3 ← «to» + w
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) w1 { start := «to», «end» := i3 }
      let i4 ← «at» + w
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bits
          { start := «at», «end» := i4 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let at1 ← «at» + w
      let v6 := index_mut_back s2
      ok (cont (iter1, v6, at1))
    else ok (cont (iter1, w1, «at»))

/-- [ogive::wires::{ogive::wires::Wires}::keep]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.keep_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (w : Std.Usize)
  (w1 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (layer : Std.Usize)
  (side : Std.Usize) (bits : Slice Std.U8) («at» : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w2, at1) => wires.Wires.keep_loop.body v v1 i i1 v2 v3 v4 v5 a
      w a1 a2 layer side bits iter1 w2 at1)
    (iter, w1, «at»)

/-- [ogive::wires::{ogive::wires::Wires}::keep]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.keep
  (self : wires.Wires) (layer : Std.Usize) (side : Std.Usize)
  (bits : Slice Std.U8) :
  Result wires.Wires
  := do
  let i := alloc.vec.Vec.len self.program.gates
  let w ←
    wires.Wires.keep_loop { start := 0#usize, «end» := i } self.program.ops
      self.program.layer self.program.fresh self.program.layers
      self.program.gates self.program.masks self.program.verdicts
      self.program.none self.groups self.w self.values self.fresh self.blinds
      layer side bits 0#usize
  ok { self with values := w }

/-- [ogive::wires::{ogive::wires::Wires}::len]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.len
  (self : wires.Wires) (layer : Std.Usize) : Result Std.Usize := do
  let i ← circuit.Program.width self.program layer
  i * self.w

/-- [ogive::wires::{ogive::wires::Wires}::term]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.term_loop0.body
  (self : wires.Wires) (a : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let w ← Array.index_usize a 0#usize
    let i ← t * self.w
    let i1 ← i + b
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w i1
    let w1 ← Array.index_usize a 1#usize
    let i3 ← t * self.w
    let i4 ← i3 + b
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w1 i4
    let i6 ← lift (i2 ^^^ i5)
    let s ← Slice.update out b i6
    ok (cont (iter1, s))

/-- [ogive::wires::{ogive::wires::Wires}::term]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.term_loop0
  (self : wires.Wires) (iter : core.ops.range.Range Std.Usize)
  (a : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (t : Std.Usize)
  (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => wires.Wires.term_loop0.body self a t iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::term]: loop body 2:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.term_loop1_loop0.body
  (v : alloc.vec.Vec Std.U8) (x : Std.Usize) (xh : Std.Usize) (y : Std.Usize)
  (yh : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← x + b
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← y + b
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i2
    let i4 ← yh + b
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i4
    let i6 ← lift (i3 ^^^ i5)
    let i7 ← lift (i1 &&& i6)
    let i8 ← xh + b
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i8
    let i10 ← y + b
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i10
    let i12 ← lift (i9 &&& i11)
    let i13 ← lift (i7 ^^^ i12)
    let i14 ← Slice.index_usize out b
    let i15 ← lift (i14 ^^^ i13)
    let s ← Slice.update out b i15
    ok (cont (iter1, s))

/-- [ogive::wires::{ogive::wires::Wires}::term]: loop 2:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.term_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  (v : alloc.vec.Vec Std.U8) (x : Std.Usize) (xh : Std.Usize) (y : Std.Usize)
  (yh : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => wires.Wires.term_loop1_loop0.body v x xh y yh iter1
      out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::term]: loop body 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.term_loop1.body
  (self : wires.Wires) (p : circuit.Program) (a : Array Std.Usize 2#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (v1 : alloc.vec.Vec Std.U8) (list1 : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a3 =>
    let a4 ← Slice.index_usize list1 a3
    let i1 ← Array.index_usize a4 0#usize
    let x ←
      wires.Wires.at
        {
          program := p,
          groups := a,
          w := i,
          values := v,
          fresh := a1,
          blinds := a2
        } i1 0#usize
    let a5 ← Slice.index_usize list1 a3
    let i2 ← Array.index_usize a5 0#usize
    let xh ←
      wires.Wires.at
        {
          program := p,
          groups := a,
          w := i,
          values := v,
          fresh := a1,
          blinds := a2
        } i2 1#usize
    let a6 ← Slice.index_usize list1 a3
    let i3 ← Array.index_usize a6 1#usize
    let y ←
      wires.Wires.at
        {
          program := p,
          groups := a,
          w := i,
          values := v,
          fresh := a1,
          blinds := a2
        } i3 0#usize
    let a7 ← Slice.index_usize list1 a3
    let i4 ← Array.index_usize a7 1#usize
    let yh ←
      wires.Wires.at
        {
          program := p,
          groups := a,
          w := i,
          values := v,
          fresh := a1,
          blinds := a2
        } i4 1#usize
    let out1 ←
      wires.Wires.term_loop1_loop0 { start := 0#usize, «end» := self.w } out v1
        x xh y yh
    ok (cont (iter1, out1))

/-- [ogive::wires::{ogive::wires::Wires}::term]: loop 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.term_loop1
  (self : wires.Wires) (iter : core.ops.range.Range Std.Usize)
  (p : circuit.Program) (a : Array Std.Usize 2#usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U8)
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (out : Slice Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (list1 : Slice (Array Std.Usize 2#usize)) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => wires.Wires.term_loop1.body self p a i v a1 a2 v1
      list1 iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::term]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.term
  (self : wires.Wires) (t : Std.Usize) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let v := self.values
  let list1 ← circuit.Program.products self.program t
  let out1 ←
    wires.Wires.term_loop0 self { start := 0#usize, «end» := self.w }
      self.blinds t out
  let i := Slice.len list1
  wires.Wires.term_loop1 self { start := 0#usize, «end» := i } self.program
    self.groups self.w v self.fresh self.blinds out1 v list1

/-- [ogive::wires::{ogive::wires::Wires}::terms]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.terms_loop.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (i2 : Std.Usize) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (layer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × Std.Usize) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        t
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i3
    if i4 = layer
    then
      let i5 ← «at» + i2
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) out { start := «at», «end» := i5 }
      let s1 ←
        wires.Wires.term
          {
            program :=
              {
                ops := v,
                layer := v1,
                fresh := i,
                layers := i1,
                gates := v2,
                masks := v3,
                verdicts := v4,
                none := v5
              },
            groups := a,
            w := i2,
            values := w,
            fresh := a1,
            blinds := a2
          } t s
      let at1 ← «at» + i2
      let v6 := index_mut_back s1
      ok (cont (iter1, v6, at1))
    else ok (cont (iter1, out, «at»))

/-- [ogive::wires::{ogive::wires::Wires}::terms]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.terms_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (i2 : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (layer : Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, at1) => wires.Wires.terms_loop.body v v1 i i1 v2 v3 v4
      v5 a i2 w a1 a2 layer iter1 out1 at1)
    (iter, out, «at»)

/-- [ogive::wires::{ogive::wires::Wires}::terms]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.terms
  (self : wires.Wires) (layer : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i ← wires.Wires.len self layer
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := alloc.vec.Vec.len self.program.gates
  wires.Wires.terms_loop { start := 0#usize, «end» := i1 } self.program.ops
    self.program.layer self.program.fresh self.program.layers
    self.program.gates self.program.masks self.program.verdicts
    self.program.none self.groups self.w self.values self.fresh self.blinds
    layer out 0#usize

/-- [ogive::wires::{ogive::wires::Wires}::add]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.add_loop.body
  («from» : Std.Usize) (before : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (after : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done after)
  | some b =>
    let i ← «from» + b
    let i1 ← Slice.index_usize before i
    let i2 ← Slice.index_usize after b
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update after b i3
    ok (cont (iter1, s))

/-- [ogive::wires::{ogive::wires::Wires}::add]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.add_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Std.Usize)
  (before : Slice Std.U8) (after : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, after1) => wires.Wires.add_loop.body «from» before iter1
      after1)
    (iter, after)

/-- [ogive::wires::{ogive::wires::Wires}::add]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.add
  (self : wires.Wires) (wire : Std.Usize) (x : Std.Usize) (side : Std.Usize) :
  Result wires.Wires
  := do
  let «to» ← wires.Wires.at self wire side
  let «from» ← wires.Wires.at self x side
  let v := self.values
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let ((before, after), split_at_mut_back) ←
    core.slice.Slice.split_at_mut s «to»
  let after1 ←
    wires.Wires.add_loop { start := 0#usize, «end» := self.w } «from» before
      after
  let s1 := split_at_mut_back (before, after1)
  let v1 := deref_mut_back s1
  ok { self with values := v1 }

/-- [ogive::wires::{ogive::wires::Wires}::linear]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.linear_loop.body
  (wire : Std.Usize) (side : Std.Usize) (terms : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : wires.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wires.Wires)
    wires.Wires)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        terms a
    let self1 ← wires.Wires.add self wire i side
    ok (cont (iter1, self1))

/-- [ogive::wires::{ogive::wires::Wires}::linear]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.linear_loop
  (iter : core.ops.range.Range Std.Usize) (self : wires.Wires)
  (wire : Std.Usize) (side : Std.Usize) (terms : alloc.vec.Vec Std.Usize) :
  Result wires.Wires
  := do
  loop
    (fun (iter1, self1) => wires.Wires.linear_loop.body wire side terms iter1
      self1)
    (iter, self)

/-- [ogive::wires::{ogive::wires::Wires}::linear]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.linear
  (self : wires.Wires) (wire : Std.Usize) (side : Std.Usize) :
  Result wires.Wires
  := do
  let «to» ← wires.Wires.at self wire side
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Op)
      self.program.ops wire
  let (w, terms) ←
    match o with
    | circuit.Op.Fresh f =>
      do
      let v := self.values
      let i ← «to» + self.w
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start := «to», «end» := i }
      let w1 ← Array.index_usize self.fresh side
      let i1 ← Shared0Usize.Insts.CoreOpsArithMulUsizeUsize.mul f self.w
      let i2 ← Shared0Usize.Insts.CoreOpsArithMulUsizeUsize.mul f self.w
      let i3 ← i2 + self.w
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          w1 { start := i1, «end» := i3 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let v1 := index_mut_back s2
      ok (v1, alloc.vec.Vec.new Std.Usize)
    | circuit.Op.One =>
      do
      let v := self.values
      let i ← «to» + self.w
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start := «to», «end» := i }
      let i1 ← Array.index_usize self.groups side
      if i1 = 0#usize
      then
        let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 255#u8
        let v1 := index_mut_back s1
        ok (v1, alloc.vec.Vec.new Std.Usize)
      else
        let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
        let v1 := index_mut_back s1
        ok (v1, alloc.vec.Vec.new Std.Usize)
    | circuit.Op.Only x g =>
      do
      let i ← Array.index_usize self.groups side
      let i1 ← lift (core.convert.num.FromUsizeBool.from (i = g))
      let terms1 ← alloc.vec.from_elem core.clone.CloneUsize x i1
      ok (self.values, terms1)
    | circuit.Op.Sum x =>
      do
      let terms1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize x
      ok (self.values, terms1)
    | circuit.Op.Dot _ => ok (self.values, alloc.vec.Vec.new Std.Usize)
  let i := alloc.vec.Vec.len terms
  wires.Wires.linear_loop { start := 0#usize, «end» := i }
    { self with values := w } wire side terms

/-- [ogive::wires::{ogive::wires::Wires}::settle]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.settle_loop.body
  (layer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : wires.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wires.Wires)
    wires.Wires)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some wire =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.program.layer wire
    if i = layer
    then
      let self1 ← wires.Wires.linear self wire 0#usize
      let self2 ← wires.Wires.linear self1 wire 1#usize
      ok (cont (iter1, self2))
    else ok (cont (iter1, self))

/-- [ogive::wires::{ogive::wires::Wires}::settle]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.settle_loop
  (iter : core.ops.range.Range Std.Usize) (self : wires.Wires)
  (layer : Std.Usize) :
  Result wires.Wires
  := do
  loop
    (fun (iter1, self1) => wires.Wires.settle_loop.body layer iter1 self1)
    (iter, self)

/-- [ogive::wires::{ogive::wires::Wires}::settle]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.settle
  (self : wires.Wires) (layer : Std.Usize) : Result wires.Wires := do
  let i := alloc.vec.Vec.len self.program.ops
  wires.Wires.settle_loop { start := 0#usize, «end» := i } self layer

/-- [ogive::wires::{ogive::wires::Wires}::kit_at]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.kit_at
  (self : wires.Wires) (m : Std.Usize) : Result Std.Usize := do
  let i ← 8#usize * self.w
  let rows ← i / nunatak.params.LANES
  let i1 ← m % rows
  let i2 ← nunatak.params.LANES * i1
  let i3 ← m / rows
  i2 + i3

/-- [ogive::wires::{ogive::wires::Wires}::bit]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.bit
  (self : wires.Wires) (wire : Std.Usize) (side : Std.Usize) (n : Std.Usize) :
  Result Std.U8
  := do
  let v := self.values
  let i ← wires.Wires.at self wire side
  let i1 ← n / 8#usize
  let i2 ← i + i1
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i2
  let i4 ← n % 8#usize
  let i5 ← i3 >>> i4
  ok (i5 &&& 1#u8)

/-- [ogive::wires::{ogive::wires::Wires}::factors]: loop body 2:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.factors_loop0_loop0_loop0.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (i2 : Std.Usize) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (turn : Std.Usize) (n : Std.Usize) (list1 : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a3 =>
    let a4 ← Slice.index_usize list1 a3
    let i3 ← Array.index_usize a4 turn
    let i4 ←
      wires.Wires.bit
        {
          program :=
            {
              ops := v,
              layer := v1,
              fresh := i,
              layers := i1,
              gates := v2,
              masks := v3,
              verdicts := v4,
              none := v5
            },
          groups := a,
          w := i2,
          values := w,
          fresh := a1,
          blinds := a2
        } i3 side n
    let v6 ← alloc.vec.Vec.push out i4
    let i5 ← 1#usize - turn
    let a5 ← Slice.index_usize list1 a3
    let i6 ← Array.index_usize a5 i5
    let i7 ←
      wires.Wires.bit
        {
          program :=
            {
              ops := v,
              layer := v1,
              fresh := i,
              layers := i1,
              gates := v2,
              masks := v3,
              verdicts := v4,
              none := v5
            },
          groups := a,
          w := i2,
          values := w,
          fresh := a1,
          blinds := a2
        } i6 side n
    let v7 ← alloc.vec.Vec.push v6 i7
    ok (cont (iter1, v7))

/-- [ogive::wires::{ogive::wires::Wires}::factors]: loop 2:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.factors_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (i2 : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (turn : Std.Usize) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (list1 : Slice (Array Std.Usize 2#usize)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => wires.Wires.factors_loop0_loop0_loop0.body v v1 i i1
      v2 v3 v4 v5 a i2 w a1 a2 side turn n list1 iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::factors]: loop body 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.factors_loop0_loop0.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (i2 : Std.Usize) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (turn : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let list1 ←
      circuit.Program.products
        {
          ops := v,
          layer := v1,
          fresh := i,
          layers := i1,
          gates := v2,
          masks := v3,
          verdicts := v4,
          none := v5
        } t
    let i3 := Slice.len list1
    let out1 ←
      wires.Wires.factors_loop0_loop0_loop0 { start := 0#usize, «end» := i3 } v
        v1 i i1 v2 v3 v4 v5 a i2 w a1 a2 side turn out n list1
    ok (cont (iter1, out1))

/-- [ogive::wires::{ogive::wires::Wires}::factors]: loop 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.factors_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (i2 : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (turn : Std.Usize) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => wires.Wires.factors_loop0_loop0.body v v1 i i1 v2 v3
      v4 v5 a i2 w a1 a2 side turn n iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::factors]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.factors_loop0.body
  (p : circuit.Program) (a : Array Std.Usize 2#usize) (i : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (turn : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let n ←
      wires.Wires.kit_at
        {
          program := p,
          groups := a,
          w := i,
          values := w,
          fresh := a1,
          blinds := a2
        } m
    let i1 := alloc.vec.Vec.len p.gates
    let out1 ←
      wires.Wires.factors_loop0_loop0 { start := 0#usize, «end» := i1 } 
        p.ops p.layer p.fresh p.layers p.gates p.masks p.verdicts p.none a i w
        a1 a2 side turn out n
    ok (cont (iter1, out1))

/-- [ogive::wires::{ogive::wires::Wires}::factors]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.factors_loop0
  (iter : core.ops.range.Range Std.Usize) (p : circuit.Program)
  (a : Array Std.Usize 2#usize) (i : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (turn : Std.Usize) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => wires.Wires.factors_loop0.body p a i w a1 a2 side
      turn iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::factors]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.factors
  (self : wires.Wires) (side : Std.Usize) (turn : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i ← 8#usize * self.w
  let i1 ← circuit.Program.slots self.program
  let i2 ← i * i1
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 ← 8#usize * self.w
  wires.Wires.factors_loop0 { start := 0#usize, «end» := i3 } self.program
    self.groups self.w self.values self.fresh self.blinds side turn out

/-- [ogive::wires::{ogive::wires::Wires}::shape]: loop body 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.shape_loop0_loop0.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (products : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some t =>
    let s ←
      circuit.Program.products
        {
          ops := v,
          layer := v1,
          fresh := i,
          layers := i1,
          gates := v2,
          masks := v3,
          verdicts := v4,
          none := v5
        } t
    let i2 := Slice.len s
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 2#u32 * i3
    let products1 ← alloc.vec.Vec.push products i4
    ok (cont (iter1, products1))

/-- [ogive::wires::{ogive::wires::Wires}::shape]: loop 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.shape_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (products : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, products1) => wires.Wires.shape_loop0_loop0.body v v1 i i1 v2
      v3 v4 v5 iter1 products1)
    (iter, products)

/-- [ogive::wires::{ogive::wires::Wires}::shape]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.shape_loop0.body
  (p : circuit.Program) (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some _ =>
    let i := alloc.vec.Vec.len p.gates
    let products1 ←
      wires.Wires.shape_loop0_loop0 { start := 0#usize, «end» := i } 
        p.ops p.layer p.fresh p.layers p.gates p.masks p.verdicts p.none
        products
    ok (cont (iter1, products1))

/-- [ogive::wires::{ogive::wires::Wires}::shape]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.shape_loop0
  (iter : core.ops.range.Range Std.Usize) (p : circuit.Program)
  (products : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, products1) => wires.Wires.shape_loop0.body p iter1 products1)
    (iter, products)

/-- [ogive::wires::{ogive::wires::Wires}::shape]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.shape (self : wires.Wires) : Result nunatak.proof.Shape := do
  let i ← 8#usize * self.w
  let i1 ← i / nunatak.params.LANES
  let products ←
    wires.Wires.shape_loop0 { start := 0#usize, «end» := i1 } self.program
      (alloc.vec.Vec.new Std.U32)
  ok { products }

/-- [ogive::wires::{ogive::wires::Wires}::sent]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.sent_loop.body
  (self : wires.Wires) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (w : Std.Usize)
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec Std.U8))) (wipe.Wiped
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        t
    let «from» ←
      wires.Wires.at
        {
          program :=
            {
              ops := v,
              layer := v1,
              fresh := i,
              layers := i1,
              gates := v2,
              masks := v3,
              verdicts := v4,
              none := v5
            },
          groups := a,
          w,
          values := w1,
          fresh := a1,
          blinds := a2
        } i2 side
    let i3 ← t * self.w
    let i4 ← t * self.w
    let i5 ← i4 + self.w
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) out { start := i3, «end» := i5 }
    let i6 ← «from» + self.w
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        w1 { start := «from», «end» := i6 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v6 := index_mut_back s2
    ok (cont (iter1, w1, v6))

/-- [ogive::wires::{ogive::wires::Wires}::sent]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.sent_loop
  (self : wires.Wires) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (w : Std.Usize) (w1 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w2, out1) => wires.Wires.sent_loop.body self v v1 i i1 v2 v3
      v4 v5 a w a1 a2 side iter1 w2 out1)
    (iter, w1, out)

/-- [ogive::wires::{ogive::wires::Wires}::sent]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.sent
  (self : wires.Wires) (side : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.program.gates
  let i1 ← i * self.w
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := alloc.vec.Vec.len self.program.gates
  wires.Wires.sent_loop self { start := 0#usize, «end» := i2 } self.program.ops
    self.program.layer self.program.fresh self.program.layers
    self.program.gates self.program.masks self.program.verdicts
    self.program.none self.groups self.w self.values self.fresh self.blinds
    side out

/-- [ogive::wires::{ogive::wires::Wires}::count]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.count (self : wires.Wires) : Result Std.Usize := do
  8#usize * self.w

/-- [ogive::wires::{ogive::wires::Wires}::rest]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.rest_loop.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (i2 : Std.Usize) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (n : Std.Usize)
  (list1 : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (x : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a3 =>
    let a4 ← Slice.index_usize list1 a3
    let i3 ← Array.index_usize a4 0#usize
    let i4 ←
      wires.Wires.bit
        {
          program :=
            {
              ops := v,
              layer := v1,
              fresh := i,
              layers := i1,
              gates := v2,
              masks := v3,
              verdicts := v4,
              none := v5
            },
          groups := a,
          w := i2,
          values := w,
          fresh := a1,
          blinds := a2
        } i3 1#usize n
    let a5 ← Slice.index_usize list1 a3
    let i5 ← Array.index_usize a5 1#usize
    let i6 ←
      wires.Wires.bit
        {
          program :=
            {
              ops := v,
              layer := v1,
              fresh := i,
              layers := i1,
              gates := v2,
              masks := v3,
              verdicts := v4,
              none := v5
            },
          groups := a,
          w := i2,
          values := w,
          fresh := a1,
          blinds := a2
        } i5 1#usize n
    let i7 ← lift (i4 &&& i6)
    let x1 ← lift (x ^^^ i7)
    ok (cont (iter1, x1))

/-- [ogive::wires::{ogive::wires::Wires}::rest]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.rest_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (i2 : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (n : Std.Usize)
  (x : Std.U8) (list1 : Slice (Array Std.Usize 2#usize)) :
  Result Std.U8
  := do
  loop
    (fun (iter1, x1) => wires.Wires.rest_loop.body v v1 i i1 v2 v3 v4 v5 a i2 w
      a1 a2 n list1 iter1 x1)
    (iter, x)

/-- [ogive::wires::{ogive::wires::Wires}::rest]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.rest
  (self : wires.Wires) (side : Std.Usize) (t : Std.Usize) (n : Std.Usize) :
  Result Std.U8
  := do
  let w ← Array.index_usize self.blinds side
  let i ← t * self.w
  let i1 ← n / 8#usize
  let i2 ← i + i1
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) w i2
  let i4 ← n % 8#usize
  let i5 ← i3 >>> i4
  let x ← lift (i5 &&& 1#u8)
  if side = 1#usize
  then
    let list1 ← circuit.Program.products self.program t
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.program.gates t
    let i7 ← wires.Wires.bit self i6 1#usize n
    let x1 ← lift (x ^^^ i7)
    let i8 := Slice.len list1
    wires.Wires.rest_loop { start := 0#usize, «end» := i8 } self.program.ops
      self.program.layer self.program.fresh self.program.layers
      self.program.gates self.program.masks self.program.verdicts
      self.program.none self.groups self.w self.values self.fresh self.blinds n
      x1 list1
  else ok x

/-- [ogive::wires::{ogive::wires::Wires}::rests]: loop body 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.rests_loop0_loop0.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (i2 : Std.Usize) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i3 ←
      wires.Wires.kit_at
        {
          program :=
            {
              ops := v,
              layer := v1,
              fresh := i,
              layers := i1,
              gates := v2,
              masks := v3,
              verdicts := v4,
              none := v5
            },
          groups := a,
          w := i2,
          values := w,
          fresh := a1,
          blinds := a2
        } m
    let i4 ←
      wires.Wires.rest
        {
          program :=
            {
              ops := v,
              layer := v1,
              fresh := i,
              layers := i1,
              gates := v2,
              masks := v3,
              verdicts := v4,
              none := v5
            },
          groups := a,
          w := i2,
          values := w,
          fresh := a1,
          blinds := a2
        } side t i3
    let v6 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, v6))

/-- [ogive::wires::{ogive::wires::Wires}::rests]: loop 1:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.rests_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (i2 : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) (m : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => wires.Wires.rests_loop0_loop0.body v v1 i i1 v2 v3 v4
      v5 a i2 w a1 a2 side m iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::rests]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.rests_loop0.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Array Std.Usize 2#usize)
  (i2 : Std.Usize) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i3 := alloc.vec.Vec.len v2
    let out1 ←
      wires.Wires.rests_loop0_loop0 { start := 0#usize, «end» := i3 } v v1 i i1
        v2 v3 v4 v5 a i2 w a1 a2 side out m
    ok (cont (iter1, out1))

/-- [ogive::wires::{ogive::wires::Wires}::rests]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.rests_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : Array Std.Usize 2#usize) (i2 : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize) (side : Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => wires.Wires.rests_loop0.body v v1 i i1 v2 v3 v4 v5 a
      i2 w a1 a2 side iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::rests]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.rests
  (self : wires.Wires) (side : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i ← 8#usize * self.w
  let i1 := alloc.vec.Vec.len self.program.gates
  let i2 ← i * i1
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 ← 8#usize * self.w
  wires.Wires.rests_loop0 { start := 0#usize, «end» := i3 } self.program.ops
    self.program.layer self.program.fresh self.program.layers
    self.program.gates self.program.masks self.program.verdicts
    self.program.none self.groups self.w self.values self.fresh self.blinds
    side out

/-- [ogive::wires::{ogive::wires::Wires}::gather]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.gather_loop.body
  (self : wires.Wires) (wires1 : Slice Std.Usize) (side : Std.Usize)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (x : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some v =>
    let i ← Slice.index_usize wires1 v
    let i1 ← wires.Wires.bit self i side n
    let i2 ← lift (core.convert.num.FromU128U8.from i1)
    let i3 ← i2 <<< v
    let x1 ← lift (x ||| i3)
    ok (cont (iter1, x1))

/-- [ogive::wires::{ogive::wires::Wires}::gather]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.gather_loop
  (iter : core.ops.range.Range Std.Usize) (self : wires.Wires)
  (wires1 : Slice Std.Usize) (side : Std.Usize) (n : Std.Usize) (x : Std.U128)
  :
  Result Std.U128
  := do
  loop
    (fun (iter1, x1) => wires.Wires.gather_loop.body self wires1 side n iter1
      x1)
    (iter, x)

/-- [ogive::wires::{ogive::wires::Wires}::gather]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.gather
  (self : wires.Wires) (wires1 : Slice Std.Usize) (side : Std.Usize)
  (n : Std.Usize) :
  Result Std.U128
  := do
  let i := Slice.len wires1
  wires.Wires.gather_loop { start := 0#usize, «end» := i } self wires1 side n
    0#u128

/-- [ogive::wires::{ogive::wires::Wires}::kits]: loop body 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop_body]
def _root_.ogive.wires.Wires.kits_loop.body
  (p : circuit.Program) (a : Array Std.Usize 2#usize) (i : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec pool.Kit)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec pool.Kit))) (wipe.Wiped (alloc.vec.Vec pool.Kit)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let s := alloc.vec.Vec.deref p.masks
    let i1 ←
      wires.Wires.gather
        {
          program := p,
          groups := a,
          w := i,
          values := w,
          fresh := a1,
          blinds := a2
        } s 0#usize n
    let i2 ← lift (UScalar.cast .U8 i1)
    let s1 := alloc.vec.Vec.deref p.masks
    let i3 ←
      wires.Wires.gather
        {
          program := p,
          groups := a,
          w := i,
          values := w,
          fresh := a1,
          blinds := a2
        } s1 1#usize n
    let i4 ← lift (UScalar.cast .U8 i3)
    let s2 := alloc.vec.Vec.deref p.verdicts
    let i5 ←
      wires.Wires.gather
        {
          program := p,
          groups := a,
          w := i,
          values := w,
          fresh := a1,
          blinds := a2
        } s2 0#usize n
    let s3 := alloc.vec.Vec.deref p.verdicts
    let i6 ←
      wires.Wires.gather
        {
          program := p,
          groups := a,
          w := i,
          values := w,
          fresh := a1,
          blinds := a2
        } s3 1#usize n
    let v ←
      alloc.vec.Vec.push out
        ({
           mask := (Array.make 2#usize [ i2, i4 ]),
           bits := (Array.make 2#usize [ i5, i6 ])
         } : pool.Kit)
    ok (cont (iter1, v))

/-- [ogive::wires::{ogive::wires::Wires}::kits]: loop 0:
    Source: 'ogive/src/wires.rs' -/
@[rust_loop]
def _root_.ogive.wires.Wires.kits_loop
  (iter : core.ops.range.Range Std.Usize) (p : circuit.Program)
  (a : Array Std.Usize 2#usize) (i : Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a1 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (a2 : Array (wipe.Wiped (alloc.vec.Vec Std.U8)) 2#usize)
  (out : wipe.Wiped (alloc.vec.Vec pool.Kit)) :
  Result (wipe.Wiped (alloc.vec.Vec pool.Kit))
  := do
  loop
    (fun (iter1, out1) => wires.Wires.kits_loop.body p a i w a1 a2 iter1 out1)
    (iter, out)

/-- [ogive::wires::{ogive::wires::Wires}::kits]:
    Source: 'ogive/src/wires.rs' -/
def _root_.ogive.wires.Wires.kits
  (self : wires.Wires) : Result (wipe.Wiped (alloc.vec.Vec pool.Kit)) := do
  let i ← 8#usize * self.w
  let v := alloc.vec.Vec.with_capacity pool.Kit i
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pool.Kit.Insts.ZeroizeZeroize) v
  let i1 ← 8#usize * self.w
  wires.Wires.kits_loop { start := 0#usize, «end» := i1 } self.program
    self.groups self.w self.values self.fresh self.blinds out

end ogive
