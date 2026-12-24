-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
import Rust.GyreHelped.Funs.CoreSrcArrayEquality
import Rust.GyreHelped.Funs.Extension
import Rust.GyreHelped.Funs.Key
import Rust.GyreHelped.Funs.Pack
import Rust.GyreHelped.Funs.Wire
import Rust.GyreHelped.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::hand_off::SHOWN_LANE]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.hand_off.SHOWN_LANE : Result Std.Usize := do
  let i ← 2#usize * key.N2
  1#usize + i

/-- [gyre_helped::hand_off::MAC_BYTES]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.hand_off.MAC_BYTES : Std.Usize := 32#usize

/-- [gyre_helped::hand_off::width]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.width (signers : Std.Usize) : Result Std.Usize := do
  let i ← 11#usize * signers
  let i1 ← key.OUTPUTS
  i1 + i

/-- [gyre_helped::hand_off::below]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.below_loop.body
  (v : Slice Std.U32) (bound : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Slice.index_usize v i
    ok (cont (iter1, ok1 && (i1 < bound)))

/-- [gyre_helped::hand_off::below]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.below_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (bound : Std.U32)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => hand_off.below_loop.body v bound iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::hand_off::below]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.below (v : Slice Std.U32) (bound : Std.U32) : Result Bool := do
  let i := Slice.len v
  hand_off.below_loop { start := 0#usize, «end» := i } v bound true

/-- [gyre_helped::hand_off::fits]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.fits_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (lengths : Bool) (values : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) (Bool ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lengths, values))
  | some s =>
    let lengths1 : Bool ←
      if lengths
      then
        do
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v s
        let i := alloc.vec.Vec.len v1
        ok (i = key.N2)
      else ok false
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v s
    let s1 := alloc.vec.Vec.deref v1
    let b ← hand_off.below s1 mldsa.ring.Q
    ok (cont (iter1, lengths1, values && b))

/-- [gyre_helped::hand_off::fits]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.fits_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (lengths : Bool) (values : Bool)
  :
  Result (Bool × Bool)
  := do
  loop
    (fun (iter1, lengths1, values1) => hand_off.fits_loop.body v iter1 lengths1
      values1)
    (iter, lengths, values)

/-- [gyre_helped::hand_off::fits]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.fits
  (ready : circuit.Ready) (lanes : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len ready.xi
  let lengths : Bool ←
    if i = key.N1
    then
      let i1 := alloc.vec.Vec.len ready.x
      if i1 = key.N2
      then
        let i2 := alloc.vec.Vec.len ready.e
        if i2 = key.N2
        then let i3 := alloc.vec.Vec.len ready.m
             ok (i3 = key.N1)
        else ok false
      else ok false
    else ok false
  let lengths1 : Bool ←
    if lengths
    then
      let i1 := alloc.vec.Vec.len ready.d
      if i1 = lanes
      then let i2 := alloc.vec.Vec.len ready.void
           ok (i2 = lanes)
      else ok false
    else ok false
  let s := alloc.vec.Vec.deref ready.xi
  let b ← hand_off.below s mldsa.ring.Q
  let s1 := alloc.vec.Vec.deref ready.x
  let b1 ← hand_off.below s1 mldsa.ring.Q
  let s2 := alloc.vec.Vec.deref ready.e
  let b2 ← hand_off.below s2 mldsa.ring.Q
  let s3 := alloc.vec.Vec.deref ready.m
  let b3 ← hand_off.below s3 mldsa.ring.Q
  let i1 := alloc.vec.Vec.len ready.d
  let (lengths2, values) ←
    hand_off.fits_loop { start := 0#usize, «end» := i1 } ready.d lengths1 (((b
      && b1) && b2) && b3)
  if lengths2
  then ct.open core.core.marker.CopyBool values
  else ok false

/-- [gyre_helped::hand_off::shown]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.shown_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fit)
  | some s =>
    if fit
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v s
      let i := alloc.vec.Vec.len v1
      ok (cont (iter1, i = key.N2))
    else ok (cont (iter1, false))

/-- [gyre_helped::hand_off::shown]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.shown_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (fit : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fit1) => hand_off.shown_loop0.body v iter1 fit1)
    (iter, fit)

/-- [gyre_helped::hand_off::shown]: loop body 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.shown_loop1_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 c
    let low ← i % 1024#u32
    let i1 ← lift (UScalar.cast .U8 low)
    let out1 ← alloc.vec.Vec.push out i1
    let i2 ← low >>> 8#i32
    let i3 ← lift (UScalar.cast .U8 i2)
    let out2 ← alloc.vec.Vec.push out1 i3
    ok (cont (iter1, out2))

/-- [gyre_helped::hand_off::shown]: loop 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.shown_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U8)
  (s : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hand_off.shown_loop1_loop0.body v s iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::shown]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.shown_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1 s
    let i ← lift (UScalar.cast_fromBool .U8 b)
    let out1 ← alloc.vec.Vec.push out i
    let out2 ←
      hand_off.shown_loop1_loop0 { start := 0#usize, «end» := key.N2 } v out1 s
    ok (cont (iter1, out2))

/-- [gyre_helped::hand_off::shown]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.shown_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hand_off.shown_loop1.body v v1 iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::shown]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.shown
  (ready : circuit.Ready) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len ready.d
  let i1 := alloc.vec.Vec.len ready.void
  let i2 := alloc.vec.Vec.len ready.d
  let fit ←
    hand_off.shown_loop0 { start := 0#usize, «end» := i2 } ready.d (i = i1)
  if fit
  then
    let i3 := alloc.vec.Vec.len ready.void
    let i4 ← hand_off.SHOWN_LANE
    let i5 ← i3 * i4
    let out := alloc.vec.Vec.with_capacity Std.U8 i5
    let i6 := alloc.vec.Vec.len ready.void
    let out1 ←
      hand_off.shown_loop1 { start := 0#usize, «end» := i6 } ready.d 
        ready.void out
    let s := alloc.vec.Vec.deref out1
    ct.open_slice core.marker.CopyU8 s
    ok out1
  else ok (alloc.vec.Vec.new Std.U8)

/-- [gyre_helped::hand_off::distinct_below]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.distinct_below_loop0_loop0.body
  (list : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let i1 ← Slice.index_usize list i
    let i2 ← Slice.index_usize list j
    if i1 = i2
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre_helped::hand_off::distinct_below]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.distinct_below_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U32) (ok1 : Bool)
  (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => hand_off.distinct_below_loop0_loop0.body list i iter1
      ok2)
    (iter, ok1)

/-- [gyre_helped::hand_off::distinct_below]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.distinct_below_loop0.body
  (list : Slice Std.U32) (bound : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Slice.index_usize list i
    let i2 ← lift (UScalar.cast .Usize i1)
    let ok2 ← if i2 >= bound
              then ok false
              else ok ok1
    let ok3 ←
      hand_off.distinct_below_loop0_loop0 { start := 0#usize, «end» := i } list
        ok2 i
    ok (cont (iter1, ok3))

/-- [gyre_helped::hand_off::distinct_below]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.distinct_below_loop0
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U32)
  (bound : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => hand_off.distinct_below_loop0.body list bound iter1
      ok2)
    (iter, ok1)

/-- [gyre_helped::hand_off::distinct_below]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.distinct_below
  (list : Slice Std.U32) (bound : Std.Usize) : Result Bool := do
  let i := Slice.len list
  hand_off.distinct_below_loop0 { start := 0#usize, «end» := i } list bound
    true

/-- [gyre_helped::hand_off::place_of]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.place_of_loop.body
  (list : Slice Std.U32) (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 := Slice.len list
    if «at» = i1
    then
      let i2 ← Slice.index_usize list i
      if i2 = x
      then ok (cont (iter1, i))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [gyre_helped::hand_off::place_of]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U32) (x : Std.U32)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => hand_off.place_of_loop.body list x iter1 at1)
    (iter, «at»)

/-- [gyre_helped::hand_off::place_of]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.place_of
  (list : Slice Std.U32) (x : Std.U32) : Result Std.Usize := do
  let «at» := Slice.len list
  let i := Slice.len list
  hand_off.place_of_loop { start := 0#usize, «end» := i } list x «at»

/-- [gyre_helped::hand_off::pack_digits]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.pack_digits_loop.body
  (e : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 5#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize e c
    let i3 ← c % 5#usize
    let i4 ← 4#usize * i3
    let i5 ← 1#u32 <<< i4
    let i6 ← mldsa.ring.mul i2 i5
    let i7 ← mldsa.ring.add i1 i6
    let i8 ← c / 5#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i8
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::pack_digits]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.pack_digits_loop
  (iter : core.ops.range.Range Std.Usize) (e : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => hand_off.pack_digits_loop.body e iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::pack_digits]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.pack_digits
  (e : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 key.E_VALUES
  hand_off.pack_digits_loop { start := 0#usize, «end» := key.N2 } e out

/-- [gyre_helped::hand_off::pack_mask]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.pack_mask_loop.body
  (m : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← 2#usize * g
    let i1 ← Slice.index_usize m i
    let i2 ← 2#usize * g
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize m i3
    let i5 ← mldsa.ring.mul i4 1024#u32
    let i6 ← mldsa.ring.add i1 i5
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::pack_mask]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.pack_mask_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => hand_off.pack_mask_loop.body m iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::pack_mask]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.pack_mask
  (m : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let out := alloc.vec.Vec.with_capacity Std.U32 key.M_VALUES
  hand_off.pack_mask_loop { start := 0#usize, «end» := key.M_VALUES } m out

/-- [gyre_helped::hand_off::{impl core::clone::Clone for gyre_helped::hand_off::Request}::clone]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Request.Insts.CoreCloneClone.clone
  (self : hand_off.Request) : Result hand_off.Request := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.groups
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.signers
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU8) self.nonces
  let i ← lift (core.clone.impls.CloneU32.clone self.level)
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.senders
  ok { groups := v, signers := v1, nonces := v2, level := i, senders := v3 }

/-- Trait implementation: [gyre_helped::hand_off::{impl core::clone::Clone for gyre_helped::hand_off::Request}]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[reducible]
def _root_.gyre_helped.hand_off.Request.Insts.CoreCloneClone : core.clone.Clone hand_off.Request
  := {
  clone := hand_off.Request.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::hand_off::{impl core::marker::StructuralPartialEq for gyre_helped::hand_off::Request}]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[reducible]
def _root_.gyre_helped.hand_off.Request.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq hand_off.Request := {
}

/-- [gyre_helped::hand_off::{impl core::cmp::PartialEq<gyre_helped::hand_off::Request> for gyre_helped::hand_off::Request}::eq]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Request.Insts.CoreCmpPartialEqRequest.eq
  (self : hand_off.Request) (other : hand_off.Request) : Result Bool := do
  if self.level = other.level
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 self.groups
        other.groups
    if b
    then
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 self.signers
          other.signers
      if b1
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
            self.nonces other.nonces
        if b2
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32
            self.senders other.senders
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [gyre_helped::hand_off::{impl core::cmp::PartialEq<gyre_helped::hand_off::Request> for gyre_helped::hand_off::Request}]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[reducible]
impl_def hand_off.Request.Insts.CoreCmpPartialEqRequest : core.cmp.PartialEq
  hand_off.Request hand_off.Request := {
  eq := hand_off.Request.Insts.CoreCmpPartialEqRequest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    hand_off.Request.Insts.CoreCmpPartialEqRequest
}

/-- [gyre_helped::hand_off::{impl core::cmp::Eq for gyre_helped::hand_off::Request}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Request.Insts.CoreCmpEq.assert_fields_are_eq
  (self : hand_off.Request) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::hand_off::{impl core::cmp::Eq for gyre_helped::hand_off::Request}]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[reducible]
def _root_.gyre_helped.hand_off.Request.Insts.CoreCmpEq : core.cmp.Eq hand_off.Request := {
  partialEqInst := hand_off.Request.Insts.CoreCmpPartialEqRequest
  assert_fields_are_eq := hand_off.Request.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::hand_off::{impl core::fmt::Debug for gyre_helped::hand_off::Request}::fmt]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Request.Insts.CoreFmtDebug.fmt
  (self : hand_off.Request) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU32) self.groups
  let dyn1 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU32) self.signers
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugVec (Array.Insts.CoreFmtDebug 64#usize
      core.fmt.DebugU8)) self.nonces
  let dyn3 := Dyn.mk _ core.fmt.DebugU32 self.level
  let dyn4 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU32))
      self.senders
  core.fmt.Formatter.debug_struct_field5_finish f (Rust.toStr "Request") (Rust.toStr
    "groups") dyn (Rust.toStr "signers") dyn1 (Rust.toStr "nonces") dyn2 (Rust.toStr "level")
    dyn3 (Rust.toStr "senders") dyn4

/-- Trait implementation: [gyre_helped::hand_off::{impl core::fmt::Debug for gyre_helped::hand_off::Request}]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[reducible]
def _root_.gyre_helped.hand_off.Request.Insts.CoreFmtDebug : core.fmt.Debug hand_off.Request := {
  fmt := hand_off.Request.Insts.CoreFmtDebug.fmt
}

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Request}::encode]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Request.encode_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v i
    let s ← lift (Array.to_slice a)
    let w1 ← wire.Writer.bytes w s
    ok (cont (iter1, w1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Request}::encode]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Request.encode_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => hand_off.Request.encode_loop.body v iter1 w1)
    (iter, w)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Request}::encode]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Request.encode
  (self : hand_off.Request) : Result (alloc.vec.Vec Std.U8) := do
  let w ← wire.Writer.new
  let s := alloc.vec.Vec.deref self.groups
  let w1 ← wire.Writer.values w s
  let s1 := alloc.vec.Vec.deref self.signers
  let w2 ← wire.Writer.values w1 s1
  let i := alloc.vec.Vec.len self.nonces
  let w3 ←
    hand_off.Request.encode_loop { start := 0#usize, «end» := i } self.nonces
      w2
  let i1 ← lift (UScalar.cast .Usize self.level)
  let w4 ← wire.Writer.number w3 i1
  let s2 := alloc.vec.Vec.deref self.senders
  let w5 ← wire.Writer.values w4 s2
  wire.Writer.finish w5

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Request}::read]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Request.read_loop.body
  (r : wire.Reader) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (nonces : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (Array
    Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.bytes, r.at, nonces))
  | some i =>
    let n := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut n)
    let i1 ← 64#usize * i
    let i2 ← 64#usize * i
    let i3 ← i2 + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let n1 := to_slice_mut_back s2
    let nonces1 ← alloc.vec.Vec.push nonces n1
    ok (cont (iter1, nonces1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Request}::read]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Request.read_loop
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (bytes : Slice Std.U8) (nonces : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, nonces1) => hand_off.Request.read_loop.body r bytes iter1
      nonces1)
    (iter, nonces)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Request}::read]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Request.read
  (r : wire.Reader) :
  Result ((core.result.Result hand_off.Request wire.Abort) × wire.Reader)
  := do
  let (r1, r2) ← wire.Reader.list r key.MOST
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← wire.Reader.list r2 key.MOST
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := alloc.vec.Vec.len val1
      let i1 ← 64#usize * i
      let (r5, r6) ← wire.Reader.impl.bytes r4 i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i2 := alloc.vec.Vec.len val1
        let nonces := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i2
        let i3 := alloc.vec.Vec.len val1
        let (s, i4, nonces1) ←
          hand_off.Request.read_loop { start := 0#usize, «end» := i3 } r6 val2
            nonces
        let (r7, r8) ← wire.Reader.number { bytes := s, «at» := i4 } key.MOST
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let level ← lift (UScalar.cast .U32 val3)
          let (r9, r10) ← wire.Reader.list r8 key.MOST
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            ok (core.result.Result.Ok
              {
                groups := val,
                signers := val1,
                nonces := nonces1,
                level,
                senders := val4
              }, r10)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r11 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                hand_off.Request (core.convert.FromSame wire.Abort) residual
            ok (r11, r10)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r9 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              hand_off.Request (core.convert.FromSame wire.Abort) residual
          ok (r9, r8)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            hand_off.Request (core.convert.FromSame wire.Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          hand_off.Request (core.convert.FromSame wire.Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        hand_off.Request (core.convert.FromSame wire.Abort) residual
    ok (r3, r2)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Request}::decode]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Request.decode
  (bytes : Slice Std.U8) :
  Result (core.result.Result hand_off.Request wire.Abort)
  := do
  let r ← wire.Reader.new bytes
  let (r1, r2) ← hand_off.Request.read r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← wire.Reader.end r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        hand_off.Request (core.convert.FromSame wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      hand_off.Request (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::hand_off::rules]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.rules
  («public» : key.Public) (request : hand_off.Request) :
  Result (core.result.Result Unit wire.Abort)
  := do
  let n := alloc.vec.Vec.len request.senders
  let b ← alloc.vec.Vec.is_empty Global request.groups
  let ok1 : Bool ←
    if b
    then ok false
    else
      let s := alloc.vec.Vec.deref request.groups
      hand_off.distinct_below s core.num.Usize.MAX
  let (public1, ok2) ←
    if ok1
    then
      do
      let i := alloc.vec.Vec.len request.signers
      let b1 : Bool ←
        if i = «public».threshold
        then
          let s := alloc.vec.Vec.deref request.signers
          hand_off.distinct_below s «public».holders
        else ok false
      ok («public», b1)
    else ok («public», false)
  let (public2, ok3) ←
    if ok2
    then
      let i := alloc.vec.Vec.len request.nonces
      let i1 := alloc.vec.Vec.len request.signers
      if i = i1
      then
        do
        let i2 ← lift (UScalar.cast .Usize request.level)
        ok (public1, decide (i2 = public1.level))
      else ok (public1, false)
    else ok (public1, false)
  let (public3, ok4) ←
    if ok3
    then
      do
      let s := alloc.vec.Vec.deref request.senders
      let ok5 ← hand_off.distinct_below s public2.helpers
      ok (public2, ok5)
    else ok (public2, false)
  let ok5 : Bool ←
    if ok4
    then
      do
      let i ← key.Public.degree public3
      let i1 ← i + public3.corrupt
      let i2 ← i1 + public3.level
      let i3 ← i2 - 1#usize
      if n > i3
      then
        let i4 ← 2#usize * n
        let i5 ← public3.helpers + public3.corrupt
        ok (i4 > i5)
      else ok false
    else ok false
  if ok5
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err wire.Abort.Rule)

/-- [gyre_helped::hand_off::label_of]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.label_of
  («public» : key.Public) (rid : Array Std.U8 64#usize)
  (request : hand_off.Request) (shown : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 108#u8, 97#u8, 98#u8, 101#u8, 108#u8
        ]))
  let s1 ← lift (Array.to_slice «public».kid)
  let s2 ← lift (Array.to_slice rid)
  let v ← hand_off.Request.encode request
  let s3 := alloc.vec.Vec.deref v
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, shown ]))
  hash.digest s s4

/-- [gyre_helped::hand_off::masks]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.masks
  (key1 : Array Std.U8 32#usize) (sender : Std.U32) (signer : Std.U32)
  (label : Array Std.U8 64#usize) (group : Std.U32) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a ← lift (core.num.U32.to_le_bytes sender)
  let j ← lift (core.num.U32.to_le_bytes signer)
  let g ← lift (core.num.U32.to_le_bytes group)
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 104#u8, 97#u8, 110#u8, 100#u8, 45#u8, 111#u8,
        102#u8, 102#u8
        ]))
  let s1 ← lift (Array.to_slice key1)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice j)
  let s4 ← lift (Array.to_slice label)
  let s5 ← lift (Array.to_slice g)
  let s6 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, s5 ]))
  hash.values s s6 n

/-- [gyre_helped::hand_off::mac]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.mac
  (key1 : Array Std.U8 32#usize) (sender : Std.U32) (signer : Std.U32)
  (label : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 109#u8, 97#u8, 99#u8
        ]))
  let s1 ← lift (Array.to_slice key1)
  let a ← lift (core.num.U32.to_le_bytes sender)
  let s2 ← lift (Array.to_slice a)
  let a1 ← lift (core.num.U32.to_le_bytes signer)
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice label)
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
  hash.short s s5

/-- [gyre_helped::hand_off::combine]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.combine_loop0_loop0.body
  (weights : Slice Std.U32) (parts : Slice (alloc.vec.Vec Std.U32))
  («from» : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a =>
    let i ← Slice.index_usize weights a
    let i1 ← lift (UScalar.cast .U64 i)
    let v ← Slice.index_usize parts a
    let i2 ← «from» + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i1 * i4
    let sum1 ← sum + i5
    let i6 ← a % 32#usize
    if i6 = 31#usize
    then
      let i7 ← mldsa.ring.reduce sum1
      let sum2 ← lift (UScalar.cast .U64 i7)
      ok (cont (iter1, sum2))
    else ok (cont (iter1, sum1))

/-- [gyre_helped::hand_off::combine]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.combine_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U32)
  (parts : Slice (alloc.vec.Vec Std.U32)) («from» : Std.Usize) (c : Std.Usize)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => hand_off.combine_loop0_loop0.body weights parts
      «from» c iter1 sum1)
    (iter, sum)

/-- [gyre_helped::hand_off::combine]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.combine_loop0.body
  (weights : Slice Std.U32) (parts : Slice (alloc.vec.Vec Std.U32))
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len weights
    let sum ←
      hand_off.combine_loop0_loop0 { start := 0#usize, «end» := i } weights
        parts «from» c 0#u64
    let i1 ← mldsa.ring.reduce sum
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::combine]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.combine_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U32)
  (parts : Slice (alloc.vec.Vec Std.U32)) («from» : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => hand_off.combine_loop0.body weights parts «from»
      iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::combine]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.combine
  (weights : Slice Std.U32) (parts : Slice (alloc.vec.Vec Std.U32))
  («from» : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  hand_off.combine_loop0 { start := 0#usize, «end» := n } weights parts «from»
    out

/-- [gyre_helped::hand_off::lane_weights]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.lane_weights_loop0.body
  (senders : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some a =>
    let i ← Slice.index_usize senders a
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← pack.point i1
    let nodes1 ← alloc.vec.Vec.push nodes i2
    ok (cont (iter1, nodes1))

/-- [gyre_helped::hand_off::lane_weights]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.lane_weights_loop0
  (iter : core.ops.range.Range Std.Usize) (senders : Slice Std.U32)
  (nodes : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, nodes1) => hand_off.lane_weights_loop0.body senders iter1
      nodes1)
    (iter, nodes)

/-- [gyre_helped::hand_off::lane_weights]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.lane_weights_loop1.body
  (iter : core.ops.range.Range Std.Usize) (targets : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done targets)
  | some s =>
    let i ← pack.lane s
    let targets1 ← alloc.vec.Vec.push targets i
    ok (cont (iter1, targets1))

/-- [gyre_helped::hand_off::lane_weights]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.lane_weights_loop1
  (iter : core.ops.range.Range Std.Usize) (targets : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, targets1) => hand_off.lane_weights_loop1.body iter1 targets1)
    (iter, targets)

/-- [gyre_helped::hand_off::lane_weights]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.lane_weights
  (senders : Slice Std.U32) (lanes : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len senders
  let nodes := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len senders
  let nodes1 ←
    hand_off.lane_weights_loop0 { start := 0#usize, «end» := i1 } senders nodes
  let targets := alloc.vec.Vec.with_capacity Std.U32 lanes
  let targets1 ←
    hand_off.lane_weights_loop1 { start := 0#usize, «end» := lanes } targets
  let s := alloc.vec.Vec.deref nodes1
  let s1 := alloc.vec.Vec.deref targets1
  pack.weights s s1

/-- [gyre_helped::hand_off::read_shown]: loop body 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.read_shown_loop0_loop0_loop0.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool)
  (low : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U32)) (Bool × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, low))
  | some c =>
    let i ← «at» + 1#usize
    let i1 ← 2#usize * c
    let i2 ← i + i1
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← «at» + 2#usize
    let i6 ← 2#usize * c
    let i7 ← i5 + i6
    let i8 ← Slice.index_usize bytes i7
    let i9 ← lift (UScalar.cast .U32 i8)
    let i10 ← i9 <<< 8#i32
    let x ← lift (i4 ||| i10)
    let ok2 ← if x >= 1024#u32
              then ok false
              else ok ok1
    let low1 ← alloc.vec.Vec.push low x
    ok (cont (iter1, ok2, low1))

/-- [gyre_helped::hand_off::read_shown]: loop 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.read_shown_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) (ok1 : Bool)
  («at» : Std.Usize) (low : alloc.vec.Vec Std.U32) :
  Result (Bool × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, ok2, low1) => hand_off.read_shown_loop0_loop0_loop0.body bytes
      «at» iter1 ok2 low1)
    (iter, ok1, low)

/-- [gyre_helped::hand_off::read_shown]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.read_shown_loop0_loop0.body
  (lanes : Std.Usize) (bytes : Slice Std.U8) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool)
  (lows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (voids : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool)) (Bool × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, lows, voids))
  | some s =>
    let i ← g * lanes
    let i1 ← i + s
    let i2 ← hand_off.SHOWN_LANE
    let «at» ← i1 * i2
    let i3 ← Slice.index_usize bytes «at»
    let ok2 ← if i3 > 1#u8
              then ok false
              else ok ok1
    let i4 ← Slice.index_usize bytes «at»
    let voids1 ← alloc.vec.Vec.push voids (i4 = 1#u8)
    let low := alloc.vec.Vec.with_capacity Std.U32 key.N2
    let (ok3, low1) ←
      hand_off.read_shown_loop0_loop0_loop0
        { start := 0#usize, «end» := key.N2 } bytes ok2 «at» low
    let lows1 ← alloc.vec.Vec.push lows low1
    ok (cont (iter1, ok3, lows1, voids1))

/-- [gyre_helped::hand_off::read_shown]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.read_shown_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (bytes : Slice Std.U8) (ok1 : Bool) (g : Std.Usize)
  (lows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (voids : alloc.vec.Vec Bool) :
  Result (Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    Bool))
  := do
  loop
    (fun (iter1, ok2, lows1, voids1) => hand_off.read_shown_loop0_loop0.body
      lanes bytes g iter1 ok2 lows1 voids1)
    (iter, ok1, lows, voids)

/-- [gyre_helped::hand_off::read_shown]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.read_shown_loop0.body
  (lanes : Std.Usize) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool)
  (d_low : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (void : alloc.vec.Vec (alloc.vec.Vec Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec (alloc.vec.Vec
    Bool))) (Bool × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec (alloc.vec.Vec Bool))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, d_low, void))
  | some g =>
    let lows := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) lanes
    let voids := alloc.vec.Vec.with_capacity Bool lanes
    let (ok2, lows1, voids1) ←
      hand_off.read_shown_loop0_loop0 { start := 0#usize, «end» := lanes }
        lanes bytes ok1 g lows voids
    let d_low1 ← alloc.vec.Vec.push d_low lows1
    let void1 ← alloc.vec.Vec.push void voids1
    ok (cont (iter1, ok2, d_low1, void1))

/-- [gyre_helped::hand_off::read_shown]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.read_shown_loop0
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (bytes : Slice Std.U8) (ok1 : Bool)
  (d_low : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (void : alloc.vec.Vec (alloc.vec.Vec Bool)) :
  Result (Bool × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec (alloc.vec.Vec Bool)))
  := do
  loop
    (fun (iter1, ok2, d_low1, void1) => hand_off.read_shown_loop0.body lanes
      bytes iter1 ok2 d_low1 void1)
    (iter, ok1, d_low, void)

/-- [gyre_helped::hand_off::read_shown]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.read_shown
  (lanes : Std.Usize) (groups : Std.Usize) (bytes : Slice Std.U8) :
  Result (core.result.Result hand_off.Shown wire.Abort)
  := do
  let i := Slice.len bytes
  let i1 ← groups * lanes
  let i2 ← hand_off.SHOWN_LANE
  let i3 ← i1 * i2
  if i != i3
  then ok (core.result.Result.Err wire.Abort.Malformed)
  else
    let d_low :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (alloc.vec.Vec Std.U32))
        groups
    let void := alloc.vec.Vec.with_capacity (alloc.vec.Vec Bool) groups
    let (ok1, d_low1, void1) ←
      hand_off.read_shown_loop0 { start := 0#usize, «end» := groups } lanes
        bytes true d_low void
    if ok1
    then ok (core.result.Result.Ok { d_low := d_low1, void := void1 })
    else ok (core.result.Result.Err wire.Abort.Malformed)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::new]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.new_loop0.body
  (a : Array Std.U8 64#usize) (groups : alloc.vec.Vec circuit.Ready)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some g =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        groups g
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 r.kid a
    if b
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::new]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.new_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (groups : alloc.vec.Vec circuit.Ready) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => hand_off.Sender.new_loop0.body a groups iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::new]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.new_loop1.body
  (i : Std.Usize) (groups : alloc.vec.Vec circuit.Ready)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some g =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        groups g
    let b ← hand_off.fits r i
    if b
    then ok (cont (iter1, ok1))
    else ok (cont (iter1, false))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::new]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.new_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (groups : alloc.vec.Vec circuit.Ready) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => hand_off.Sender.new_loop1.body i groups iter1 ok2)
    (iter, ok1)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::new]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Sender.new
  («public» : key.Public) (key1 : key.HelperKey) (kid : Array Std.U8 64#usize)
  (rid : Array Std.U8 64#usize) (shape : Array Std.Usize 3#usize)
  (groups : alloc.vec.Vec circuit.Ready) :
  Result (Option hand_off.Sender)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 kid «public».kid
  let ok1 : Bool ←
    if b
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize shape
        (Array.make 3#usize [
          «public».helpers, «public».corrupt, «public».lanes
          ])
    else ok false
  let ok2 ← if ok1
            then key.HelperKey.serves key1 «public»
            else ok false
  let i := alloc.vec.Vec.len groups
  let ok3 ←
    hand_off.Sender.new_loop0 { start := 0#usize, «end» := i } «public».kid
      groups ok2
  let i1 := alloc.vec.Vec.len groups
  let ok4 ←
    hand_off.Sender.new_loop1 { start := 0#usize, «end» := i1 } «public».lanes
      groups ok3
  let i2 := alloc.vec.Vec.len groups
  let spent ← alloc.vec.from_elem core.clone.CloneBool false i2
  if ok4
  then ok (some { key := key1, kid, rid, groups, spent })
  else ok none

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::is_spent]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Sender.is_spent
  (self : hand_off.Sender) (group : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.spent
  if group < i
  then
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) 
      self.spent group
  else ok false

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::sent]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.sent_loop0.body
  (hk : key.HelperKey) (v : alloc.vec.Vec Std.U32)
  (v0 : alloc.vec.Vec (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (key.HelperKey × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (hk, out))
  | some q =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v q
    let i1 ← lift (UScalar.cast .Usize i)
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (extension.Ext 11#usize))) hk.k i1
    let s := alloc.vec.Vec.deref v1
    let s1 := alloc.vec.Vec.deref v0
    let tag ← key.inner s s1
    let out1 ← extension.Ext.push_to tag out
    ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::sent]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.sent_loop0
  (iter : core.ops.range.Range Std.Usize) (hk : key.HelperKey)
  (v : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.U32)
  (v0 : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (key.HelperKey × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => hand_off.Sender.sent_loop0.body hk v v0 iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::sent]: loop body 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.sent_loop1_loop0.body
  (pad : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad c
    let i2 ← mldsa.ring.sub i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out c
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::sent]: loop 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.sent_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (pad : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => hand_off.Sender.sent_loop1_loop0.body pad iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::sent]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.sent_loop1.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (label : Array Std.U8 64#usize) (g : Std.U32) (me : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 q
    let i ← lift (UScalar.cast .Usize j)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let i1 := alloc.vec.Vec.len out
    let pad ← hand_off.masks a me j label g i1
    let i2 := alloc.vec.Vec.len out
    let out1 ←
      hand_off.Sender.sent_loop1_loop0 { start := 0#usize, «end» := i2 } out
        pad
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) pad
    ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::sent]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.sent_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (label : Array Std.U8 64#usize) (g : Std.U32) (out : alloc.vec.Vec Std.U32)
  (me : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => hand_off.Sender.sent_loop1.body v v1 label g me iter1
      out1)
    (iter, out)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::sent]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Sender.sent
  (self : hand_off.Sender) (request : hand_off.Request)
  (label : Array Std.U8 64#usize) (p : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let g ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      request.groups p
  let i ← lift (UScalar.cast .Usize g)
  let group ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
      self.groups i
  let s := alloc.vec.Vec.deref group.e
  let e ← hand_off.pack_digits s
  let i1 := alloc.vec.Vec.len request.signers
  let i2 ← hand_off.width i1
  let out := alloc.vec.Vec.with_capacity Std.U32 i2
  let s1 := alloc.vec.Vec.deref group.xi
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s1
  let s2 := alloc.vec.Vec.deref group.x
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out1 s2
  let s3 := alloc.vec.Vec.deref e
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out2 s3
  let s4 := alloc.vec.Vec.deref group.m
  let m ← hand_off.pack_mask s4
  let s5 := alloc.vec.Vec.deref m
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out3 s5
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) m
  let s6 := alloc.vec.Vec.deref e
  let s7 := alloc.vec.Vec.deref group.xi
  let s8 := alloc.vec.Vec.deref group.x
  let v0 ← key.vector s6 s7 s8
  let i3 := alloc.vec.Vec.len request.signers
  let (hk, out5) ←
    hand_off.Sender.sent_loop0 { start := 0#usize, «end» := i3 } self.key
      request.signers out4 v0
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize)) v0
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) e
  let me ← lift (UScalar.cast .U32 hk.me)
  let i4 := alloc.vec.Vec.len request.signers
  hand_off.Sender.sent_loop1 { start := 0#usize, «end» := i4 } hk.holders
    request.signers label g out5 me

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::hand_off]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.hand_off_loop0.body
  (v : alloc.vec.Vec circuit.Ready) (v1 : alloc.vec.Vec Bool)
  (v2 : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) (fresh : Bool) (shown : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool ×
    (alloc.vec.Vec Std.U8)) (Bool × Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, fresh, shown))
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 p
    let g ← lift (UScalar.cast .Usize i)
    let i1 := alloc.vec.Vec.len v
    if g >= i1
    then ok (cont (iter1, false, fresh, shown))
    else
      let fresh1 : Bool ←
        if fresh
        then
          do
          let b ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1
              g
          ok (¬ b)
        else ok false
      let r ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          circuit.Ready) v g
      let v3 ← hand_off.shown r
      let s := alloc.vec.Vec.deref v3
      let shown1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 shown s
      ok (cont (iter1, ok1, fresh1, shown1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::hand_off]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.hand_off_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Ready)
  (v1 : alloc.vec.Vec Bool) (v2 : alloc.vec.Vec Std.U32) (ok1 : Bool)
  (fresh : Bool) (shown : alloc.vec.Vec Std.U8) :
  Result (Bool × Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, ok2, fresh1, shown1) => hand_off.Sender.hand_off_loop0.body v
      v1 v2 iter1 ok2 fresh1 shown1)
    (iter, ok1, fresh, shown)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::hand_off]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.hand_off_loop1.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (p : key.Pin)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec circuit.Ready) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec (Array Std.U8 64#usize))
  (i1 : Std.U32) (v7 : alloc.vec.Vec Std.U32) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (v8 : alloc.vec.Vec Bool)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Bool) × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v8, values))
  | some p1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v4 p1
    let i3 ← lift (UScalar.cast .Usize i2)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v8
        i3
    let v9 := index_mut_back true
    let one ←
      hand_off.Sender.sent
        {
          key :=
            { me := i, kid := a, k := v, holders := v1, peers := v2, pin := p },
          kid := a1,
          rid := a2,
          groups := v3,
          spent := v9
        }
        { groups := v4, signers := v5, nonces := v6, level := i1, senders := v7
        } label p1
    let s := alloc.vec.Vec.deref one
    let values1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values s
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) one
    ok (cont (iter1, v9, values1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::hand_off]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.hand_off_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (p : key.Pin)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec circuit.Ready) (v4 : alloc.vec.Vec Bool)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec (Array Std.U8 64#usize)) (i1 : Std.U32)
  (v8 : alloc.vec.Vec Std.U32) (label : Array Std.U8 64#usize)
  (values : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v9, values1) => hand_off.Sender.hand_off_loop1.body i a v v1
      v2 p a1 a2 v3 v5 v6 v7 i1 v8 label iter1 v9 values1)
    (iter, v4, values)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::hand_off]: loop body 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.Sender.hand_off_loop2.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (me : Std.U32) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (w : wire.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Writer)
    wire.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some q =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 q
    let i ← lift (UScalar.cast .Usize j)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let a1 ← hand_off.mac a me j label
    let s ← lift (Array.to_slice a1)
    let w1 ← wire.Writer.bytes w s
    ok (cont (iter1, w1))

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::hand_off]: loop 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.Sender.hand_off_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (me : Std.U32) (label : Array Std.U8 64#usize) (w : wire.Writer) :
  Result wire.Writer
  := do
  loop
    (fun (iter1, w1) => hand_off.Sender.hand_off_loop2.body v v1 me label iter1
      w1)
    (iter, w)

/-- [gyre_helped::hand_off::{gyre_helped::hand_off::Sender}::hand_off]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Sender.hand_off
  (self : hand_off.Sender) («public» : key.Public) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) ×
    hand_off.Sender)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 «public».kid
      self.kid
  if b
  then ok (core.result.Result.Err wire.Abort.Rule, self)
  else
    let b1 ← key.HelperKey.serves self.key «public»
    if b1
    then
      let r ← hand_off.Request.decode incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← hand_off.rules «public» val
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let me ← lift (UScalar.cast .U32 self.key.me)
          let s := alloc.vec.Vec.deref val.senders
          let i ← hand_off.place_of s me
          let i1 := alloc.vec.Vec.len val.senders
          let i2 := alloc.vec.Vec.len val.groups
          let (ok1, fresh, shown) ←
            hand_off.Sender.hand_off_loop0 { start := 0#usize, «end» := i2 }
              self.groups self.spent val.groups (i < i1) true
              (alloc.vec.Vec.new Std.U8)
          if ok1
          then
            if fresh
            then
              let s1 := alloc.vec.Vec.deref shown
              let label ← hand_off.label_of «public» self.rid val s1
              let i3 := alloc.vec.Vec.len val.groups
              let i4 ← hand_off.width «public».threshold
              let i5 ← i3 * i4
              let values := alloc.vec.Vec.with_capacity Std.U32 i5
              let i6 := alloc.vec.Vec.len val.groups
              let (v, values1) ←
                hand_off.Sender.hand_off_loop1
                  { start := 0#usize, «end» := i6 } self.key.me self.key.kid
                  self.key.k self.key.holders self.key.peers self.key.pin
                  self.kid self.rid self.groups self.spent val.groups
                  val.signers val.nonces val.level val.senders label values
              let w ← wire.Writer.new
              let s2 := alloc.vec.Vec.deref values1
              let w1 ← wire.Writer.values w s2
              let _ ←
                alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)
                  values1
              let i7 := alloc.vec.Vec.len val.signers
              let w2 ←
                hand_off.Sender.hand_off_loop2
                  { start := 0#usize, «end» := i7 } self.key.holders
                  val.signers me label w1
              let v1 ← wire.Writer.finish w2
              ok (core.result.Result.Ok v1, { self with spent := v })
            else ok (core.result.Result.Err wire.Abort.Rule, self)
          else ok (core.result.Result.Err wire.Abort.Rule, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort)
              residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame wire.Abort) residual
        ok (r1, self)
    else ok (core.result.Result.Err wire.Abort.Rule, self)

/-- [gyre_helped::hand_off::read_reply]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.read_reply_loop.body
  (raw : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done macs)
  | some q =>
    let m := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut m)
    let i ← hand_off.MAC_BYTES * q
    let i1 ← hand_off.MAC_BYTES * q
    let i2 ← i1 + hand_off.MAC_BYTES
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) raw { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let m1 := to_slice_mut_back s2
    let macs1 ← alloc.vec.Vec.push macs m1
    ok (cont (iter1, macs1))

/-- [gyre_helped::hand_off::read_reply]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.read_reply_loop
  (iter : core.ops.range.Range Std.Usize) (raw : Slice Std.U8)
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, macs1) => hand_off.read_reply_loop.body raw iter1 macs1)
    (iter, macs)

/-- [gyre_helped::hand_off::read_reply]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.read_reply
  (bytes : Slice Std.U8) (values : Std.Usize) (signers : Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) wire.Abort)
  := do
  let r ← wire.Reader.new bytes
  let (r1, r2) ← wire.Reader.values r values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← hand_off.MAC_BYTES * signers
    let (r3, r4) ← wire.Reader.impl.bytes r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← wire.Reader.end r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let macs := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) signers
        let macs1 ←
          hand_off.read_reply_loop { start := 0#usize, «end» := signers } val1
            macs
        ok (core.result.Result.Ok (val, macs1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 32#usize)))
          (core.convert.FromSame wire.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 32#usize)))
        (core.convert.FromSame wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 32#usize)))
      (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::hand_off::collect]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.collect_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec Std.U32)
  (t : Std.Usize) (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, macs, ok1))
  | some a =>
    let v1 ← Slice.index_usize replies a
    let s := alloc.vec.Vec.deref v1
    let i := alloc.vec.Vec.len v
    let i1 ← i * each
    let r ← hand_off.read_reply s i1 t
    match r with
    | core.result.Result.Ok p =>
      let (v2, m) := p
      let parts1 ← alloc.vec.Vec.push parts v2
      let macs1 ← alloc.vec.Vec.push macs m
      ok (cont (iter1, parts1, macs1, ok1))
    | core.result.Result.Err _ => ok (cont (iter1, parts, macs, false))

/-- [gyre_helped::hand_off::collect]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.collect_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec Std.U32)
  (t : Std.Usize) (each : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) (ok1 : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 32#usize))) × Bool)
  := do
  loop
    (fun (iter1, parts1, macs1, ok2) => hand_off.collect_loop0.body replies v t
      each iter1 parts1 macs1 ok2)
    (iter, parts, macs, ok1)

/-- [gyre_helped::hand_off::collect]: loop body 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.collect_loop1_loop0.body
  (void : alloc.vec.Vec (alloc.vec.Vec Bool)) (each : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lw : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (group : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done group)
  | some s =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Bool)) void p
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v s
    if b
    then
      let group1 ← alloc.vec.Vec.push group (alloc.vec.Vec.new Std.U32)
      ok (cont (iter1, group1))
    else
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) lw s
      let s1 := alloc.vec.Vec.deref v1
      let s2 := alloc.vec.Vec.deref parts
      let i ← p * each
      let v2 ← hand_off.combine s1 s2 i each
      let group1 ← alloc.vec.Vec.push group v2
      ok (cont (iter1, group1))

/-- [gyre_helped::hand_off::collect]: loop 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.collect_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (void : alloc.vec.Vec (alloc.vec.Vec Bool)) (each : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lw : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (p : Std.Usize)
  (group : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, group1) => hand_off.collect_loop1_loop0.body void each parts
      lw p iter1 group1)
    (iter, group)

/-- [gyre_helped::hand_off::collect]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.collect_loop1.body
  (lanes : Std.Usize) (void : alloc.vec.Vec (alloc.vec.Vec Bool))
  (each : Std.Usize) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lw : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some p =>
    let group := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) lanes
    let group1 ←
      hand_off.collect_loop1_loop0 { start := 0#usize, «end» := lanes } void
        each parts lw p group
    let shares1 ← alloc.vec.Vec.push shares group1
    ok (cont (iter1, shares1))

/-- [gyre_helped::hand_off::collect]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.collect_loop1
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (void : alloc.vec.Vec (alloc.vec.Vec Bool)) (each : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lw : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (shares : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, shares1) => hand_off.collect_loop1.body lanes void each parts
      lw iter1 shares1)
    (iter, shares)

/-- [gyre_helped::hand_off::collect]: loop body 5:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.collect_loop2_loop0_loop0.body
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (q : Std.Usize) (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 32#usize))) macs a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v q
    let i ← Array.index_usize a1 b
    let i1 ← Array.index_usize x b
    let i2 ← lift (i1 ^^^ i)
    let a2 ← Array.update x b i2
    ok (cont (iter1, a2))

/-- [gyre_helped::hand_off::collect]: loop 5:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.collect_loop2_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (q : Std.Usize) (x : Array Std.U8 32#usize) (a : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, x1) => hand_off.collect_loop2_loop0_loop0.body macs q a iter1
      x1)
    (iter, x)

/-- [gyre_helped::hand_off::collect]: loop body 4:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.collect_loop2_loop0.body
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (q : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let x1 ←
      hand_off.collect_loop2_loop0_loop0
        { start := 0#usize, «end» := 32#usize } macs q x a
    ok (cont (iter1, x1))

/-- [gyre_helped::hand_off::collect]: loop 4:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.collect_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (q : Std.Usize) (x : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, x1) => hand_off.collect_loop2_loop0.body macs q iter1 x1)
    (iter, x)

/-- [gyre_helped::hand_off::collect]: loop body 3:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.collect_loop2.body
  (rid : Array Std.U8 64#usize) (shown : Slice Std.U8)
  (request_bytes : Slice Std.U8)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (takes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done takes)
  | some q =>
    let x := Array.repeat 32#usize 0#u8
    let i := alloc.vec.Vec.len macs
    let x1 ←
      hand_off.collect_loop2_loop0 { start := 0#usize, «end» := i } macs q x
    let take ← alloc.slice.Slice.to_vec core.clone.CloneU8 request_bytes
    let s ← lift (Array.to_slice rid)
    let take1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 take s
    let take2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 take1 shown
    let s1 ← lift (Array.to_slice x1)
    let take3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 take2 s1
    let takes1 ← alloc.vec.Vec.push takes take3
    ok (cont (iter1, takes1))

/-- [gyre_helped::hand_off::collect]: loop 3:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.collect_loop2
  (iter : core.ops.range.Range Std.Usize) (rid : Array Std.U8 64#usize)
  (shown : Slice Std.U8) (request_bytes : Slice Std.U8)
  (macs : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (takes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, takes1) => hand_off.collect_loop2.body rid shown request_bytes
      macs iter1 takes1)
    (iter, takes)

/-- [gyre_helped::hand_off::collect]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.collect
  («public» : key.Public) (rid : Array Std.U8 64#usize) (shown : Slice Std.U8)
  (request_bytes : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result hand_off.Handed wire.Abort)
  := do
  let r ← hand_off.Request.decode request_bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← hand_off.rules «public» val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i := alloc.vec.Vec.len val.groups
      let r2 ← hand_off.read_shown «public».lanes i shown
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i1 := Slice.len replies
        let i2 := alloc.vec.Vec.len val.senders
        if i1 != i2
        then ok (core.result.Result.Err wire.Abort.Malformed)
        else
          let label ← hand_off.label_of «public» rid val shown
          let t := alloc.vec.Vec.len val.signers
          let i3 := alloc.vec.Vec.len val.signers
          let each ← hand_off.width i3
          let i4 := Slice.len replies
          let parts := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i4
          let i5 := Slice.len replies
          let macs :=
            alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.U8 32#usize))
              i5
          let i6 := Slice.len replies
          let (parts1, macs1, ok1) ←
            hand_off.collect_loop0 { start := 0#usize, «end» := i6 } replies
              val.groups t each parts macs true
          if ok1
          then
            let s := alloc.vec.Vec.deref val.senders
            let lw ← hand_off.lane_weights s «public».lanes
            let i7 := alloc.vec.Vec.len val.groups
            let shares :=
              alloc.vec.Vec.with_capacity (alloc.vec.Vec (alloc.vec.Vec
                Std.U32)) i7
            let i8 := alloc.vec.Vec.len val.groups
            let shares1 ←
              hand_off.collect_loop1 { start := 0#usize, «end» := i8 }
                «public».lanes val1.void each parts1 lw shares
            let takes := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
            let takes1 ←
              hand_off.collect_loop2 { start := 0#usize, «end» := t } rid shown
                request_bytes macs1 takes
            ok (core.result.Result.Ok
              {
                label,
                request := val,
                shares := shares1,
                d_low := val1.d_low,
                void := val1.void,
                takes := takes1
              })
          else ok (core.result.Result.Err wire.Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          hand_off.Handed (core.convert.FromSame wire.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        hand_off.Handed (core.convert.FromSame wire.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      hand_off.Handed (core.convert.FromSame wire.Abort) residual

/-- [gyre_helped::hand_off::{impl core::ops::drop::Drop for gyre_helped::hand_off::Share}::drop]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.Share.Insts.CoreOpsDropDrop.drop
  (self : hand_off.Share) : Result hand_off.Share := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.values
  ok { self with values := v }

/-- Trait implementation: [gyre_helped::hand_off::{impl core::ops::drop::Drop for gyre_helped::hand_off::Share}]
    Source: 'gyre-helped/src/hand_off.rs' -/
@[reducible]
def _root_.gyre_helped.hand_off.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop hand_off.Share
  := {
  drop := hand_off.Share.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::hand_off::shares_of_group]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.shares_of_group_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (label : Array Std.U8 64#usize) (me : Std.U32) (group : Std.U32)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done streams)
  | some a =>
    let sender ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 a
    let i ← lift (UScalar.cast .Usize sender)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let v2 ← hand_off.masks a1 sender me label group each
    let streams1 ← alloc.vec.Vec.push streams v2
    ok (cont (iter1, streams1))

/-- [gyre_helped::hand_off::shares_of_group]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.shares_of_group_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (label : Array Std.U8 64#usize) (me : Std.U32) (group : Std.U32)
  (each : Std.Usize) (streams : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, streams1) => hand_off.shares_of_group_loop0.body v v1 label me
      group each iter1 streams1)
    (iter, streams)

/-- [gyre_helped::hand_off::shares_of_group]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.shares_of_group_loop1.body
  (v : alloc.vec.Vec Std.U32) (label : Array Std.U8 64#usize)
  (d_low : Slice (alloc.vec.Vec Std.U32)) (void : Slice Bool) (group : Std.U32)
  (each : Std.Usize) (streams : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lw : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec hand_off.Share)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hand_off.Share)) (alloc.vec.Vec hand_off.Share))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let b ← Slice.index_usize void s
    if b
    then ok (cont (iter1, out))
    else
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) lw s
      let s1 := alloc.vec.Vec.deref v1
      let s2 := alloc.vec.Vec.deref streams
      let values ← hand_off.combine s1 s2 0#usize each
      let signers ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
      let i ← lift (UScalar.cast .U32 s)
      let v2 ← Slice.index_usize d_low s
      let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v2
      let out1 ←
        alloc.vec.Vec.push out
          ({ label, group, lane := i, signers, d_low := v3, values } :
          hand_off.Share)
      ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::shares_of_group]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.shares_of_group_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (label : Array Std.U8 64#usize) (d_low : Slice (alloc.vec.Vec Std.U32))
  (void : Slice Bool) (out : alloc.vec.Vec hand_off.Share) (group : Std.U32)
  (each : Std.Usize) (streams : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (lw : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec hand_off.Share)
  := do
  loop
    (fun (iter1, out1) => hand_off.shares_of_group_loop1.body v label d_low
      void group each streams lw iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::shares_of_group]: loop body 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.shares_of_group_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some a =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) streams a
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let streams1 := index_mut_back v1
    ok (cont (iter1, streams1))

/-- [gyre_helped::hand_off::shares_of_group]: loop 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.shares_of_group_loop2
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result Unit
  := do
  loop
    (fun (iter1, streams1) => hand_off.shares_of_group_loop2.body iter1
      streams1)
    (iter, streams)

/-- [gyre_helped::hand_off::shares_of_group]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.shares_of_group
  (key1 : key.HolderKey) (request : hand_off.Request)
  (label : Array Std.U8 64#usize) (d_low : Slice (alloc.vec.Vec Std.U32))
  (void : Slice Bool) (p : Std.Usize) (out : alloc.vec.Vec hand_off.Share) :
  Result (alloc.vec.Vec hand_off.Share)
  := do
  let me ← lift (UScalar.cast .U32 key1.me)
  let group ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      request.groups p
  let i := alloc.vec.Vec.len request.signers
  let each ← hand_off.width i
  let i1 := alloc.vec.Vec.len request.senders
  let streams := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i1
  let i2 := alloc.vec.Vec.len request.senders
  let streams1 ←
    hand_off.shares_of_group_loop0 { start := 0#usize, «end» := i2 }
      key1.helpers request.senders label me group each streams
  let s := alloc.vec.Vec.deref request.senders
  let i3 := Slice.len void
  let lw ← hand_off.lane_weights s i3
  let i4 := Slice.len void
  let out1 ←
    hand_off.shares_of_group_loop1 { start := 0#usize, «end» := i4 }
      request.signers label d_low void out group each streams1 lw
  let i5 := alloc.vec.Vec.len streams1
  hand_off.shares_of_group_loop2 { start := 0#usize, «end» := i5 } streams1
  ok out1

/-- [gyre_helped::hand_off::live_place]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.live_place_loop.body
  (nonces : Slice (Array Std.U8 64#usize)) (nonce : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 := Slice.len nonces
    if «at» = i1
    then
      let a ← Slice.index_usize nonces i
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a nonce
      if b
      then ok (cont (iter1, i))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [gyre_helped::hand_off::live_place]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.live_place_loop
  (iter : core.ops.range.Range Std.Usize)
  (nonces : Slice (Array Std.U8 64#usize)) (nonce : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => hand_off.live_place_loop.body nonces nonce iter1 at1)
    (iter, «at»)

/-- [gyre_helped::hand_off::live_place]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.live_place
  (nonces : Slice (Array Std.U8 64#usize)) (nonce : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  let «at» := Slice.len nonces
  let i := Slice.len nonces
  hand_off.live_place_loop { start := 0#usize, «end» := i } nonces nonce «at»

/-- [gyre_helped::hand_off::accept]: loop body 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.accept_loop0.body
  (nonces : alloc.vec.Vec (Array Std.U8 64#usize)) (live : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    if i != live
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) nonces i
      let kept1 ← alloc.vec.Vec.push kept a
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [gyre_helped::hand_off::accept]: loop 0:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.accept_loop0
  (iter : core.ops.range.Range Std.Usize)
  (nonces : alloc.vec.Vec (Array Std.U8 64#usize)) (live : Std.Usize)
  (kept : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, kept1) => hand_off.accept_loop0.body nonces live iter1 kept1)
    (iter, kept)

/-- [gyre_helped::hand_off::accept]: loop body 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.accept_loop1_loop0.body
  (m : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (expected : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expected)
  | some b =>
    let i ← Array.index_usize m b
    let i1 ← Array.index_usize expected b
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update expected b i2
    ok (cont (iter1, a))

/-- [gyre_helped::hand_off::accept]: loop 2:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.accept_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U8 32#usize)
  (m : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, expected1) => hand_off.accept_loop1_loop0.body m iter1
      expected1)
    (iter, expected)

/-- [gyre_helped::hand_off::accept]: loop body 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.accept_loop1.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (me : Std.U32) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expected)
  | some a =>
    let sender ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 a
    let i ← lift (UScalar.cast .Usize sender)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let m ← hand_off.mac a1 sender me label
    let expected1 ←
      hand_off.accept_loop1_loop0 { start := 0#usize, «end» := 32#usize }
        expected m
    ok (cont (iter1, expected1))

/-- [gyre_helped::hand_off::accept]: loop 1:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.accept_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (me : Std.U32) (label : Array Std.U8 64#usize)
  (expected : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, expected1) => hand_off.accept_loop1.body v v1 me label iter1
      expected1)
    (iter, expected)

/-- [gyre_helped::hand_off::accept]: loop body 3:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.accept_loop2.body
  (expected : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some b =>
    let i ← Array.index_usize expected b
    let differ1 ← lift (differ ||| i)
    ok (cont (iter1, differ1))

/-- [gyre_helped::hand_off::accept]: loop 3:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.accept_loop2
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U8 32#usize)
  (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => hand_off.accept_loop2.body expected iter1 differ1)
    (iter, differ)

/-- [gyre_helped::hand_off::accept]: loop body 4:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hand_off.accept_loop3.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v2 : alloc.vec.Vec (extension.Ext 11#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (p : key.Pin)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec (Array Std.U8 64#usize)) (i1 : Std.U32)
  (v8 : alloc.vec.Vec Std.U32)
  (d_low : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (void : alloc.vec.Vec (alloc.vec.Vec Bool)) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec hand_off.Share)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    hand_off.Share)) (alloc.vec.Vec hand_off.Share))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p1 =>
    let v9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U32))) d_low p1
    let s := alloc.vec.Vec.deref v9
    let v10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Bool)) void p1
    let s1 := alloc.vec.Vec.deref v10
    let out1 ←
      hand_off.shares_of_group
        {
          me := i,
          kid := a,
          s1 := v,
          sigma := v1,
          k := v2,
          holders := v3,
          helpers := v4,
          pin := p
        }
        { groups := v5, signers := v6, nonces := v7, level := i1, senders := v8
        } label s s1 p1 out
    ok (cont (iter1, out1))

/-- [gyre_helped::hand_off::accept]: loop 4:
    Source: 'gyre-helped/src/hand_off.rs' -/
@[rust_loop]
def _root_.gyre_helped.hand_off.accept_loop3
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  (v2 : alloc.vec.Vec (extension.Ext 11#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (p : key.Pin)
  (v5 : alloc.vec.Vec Std.U32) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec (Array Std.U8 64#usize)) (i1 : Std.U32)
  (v8 : alloc.vec.Vec Std.U32)
  (d_low : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (void : alloc.vec.Vec (alloc.vec.Vec Bool)) (label : Array Std.U8 64#usize)
  (out : alloc.vec.Vec hand_off.Share) :
  Result (alloc.vec.Vec hand_off.Share)
  := do
  loop
    (fun (iter1, out1) => hand_off.accept_loop3.body i a v v1 v2 v3 v4 p v5 v6
      v7 i1 v8 d_low void label iter1 out1)
    (iter, out)

/-- [gyre_helped::hand_off::accept]:
    Source: 'gyre-helped/src/hand_off.rs' -/
def _root_.gyre_helped.hand_off.accept
  («public» : key.Public) (key1 : key.HolderKey)
  (nonces : alloc.vec.Vec (Array Std.U8 64#usize)) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec hand_off.Share) wire.Abort) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let b ← key.HolderKey.serves key1 «public»
  if b
  then
    let r ← wire.Reader.new incoming
    let (r1, r2) ← hand_off.Request.read r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r3, r4) ← wire.Reader.digest r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i := alloc.vec.Vec.len val.groups
        let i1 ← i * «public».lanes
        let i2 ← hand_off.SHOWN_LANE
        let i3 ← i1 * i2
        let (r5, r6) ← wire.Reader.impl.bytes r4 i3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r7, r8) ← wire.Reader.short r6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let r9 ← wire.Reader.end r8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r10 ← hand_off.rules «public» val
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let me ← lift (UScalar.cast .U32 key1.me)
                let s := alloc.vec.Vec.deref val.signers
                let «at» ← hand_off.place_of s me
                let i4 := alloc.vec.Vec.len val.signers
                if «at» = i4
                then ok (core.result.Result.Err wire.Abort.Rule, nonces)
                else
                  let i5 := alloc.vec.Vec.len val.groups
                  let r11 ← hand_off.read_shown «public».lanes i5 val2
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r11
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val4 =>
                    let s1 := alloc.vec.Vec.deref nonces
                    let a ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                        64#usize)) val.nonces «at»
                    let live ← hand_off.live_place s1 a
                    let i6 := alloc.vec.Vec.len nonces
                    if live = i6
                    then ok (core.result.Result.Err wire.Abort.Nonce, nonces)
                    else
                      let i7 := alloc.vec.Vec.len nonces
                      let kept :=
                        alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i7
                      let i8 := alloc.vec.Vec.len nonces
                      let kept1 ←
                        hand_off.accept_loop0 { start := 0#usize, «end» := i8 }
                          nonces live kept
                      let label ← hand_off.label_of «public» val1 val val2
                      let i9 := alloc.vec.Vec.len val.senders
                      let expected ←
                        hand_off.accept_loop1 { start := 0#usize, «end» := i9 }
                          key1.helpers val.senders me label val3
                      let differ ←
                        hand_off.accept_loop2
                          { start := 0#usize, «end» := 32#usize } expected 0#u8
                      let b1 ←
                        ct.open core.core.marker.CopyBool (differ != 0#u8)
                      if b1
                      then ok (core.result.Result.Err wire.Abort.Echo, kept1)
                      else
                        let i10 := alloc.vec.Vec.len val.groups
                        let out ←
                          hand_off.accept_loop3
                            { start := 0#usize, «end» := i10 } key1.me 
                            key1.kid key1.s1 key1.sigma key1.k key1.holders
                            key1.helpers key1.pin val.groups val.signers
                            val.nonces val.level val.senders val4.d_low
                            val4.void label (alloc.vec.Vec.new hand_off.Share)
                        ok (core.result.Result.Ok out, kept1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r12 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec hand_off.Share) (core.convert.FromSame
                        wire.Abort) residual
                    ok (r12, nonces)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec hand_off.Share) (core.convert.FromSame
                    wire.Abort) residual
                ok (r11, nonces)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r10 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec hand_off.Share) (core.convert.FromSame
                  wire.Abort) residual
              ok (r10, nonces)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec hand_off.Share) (core.convert.FromSame
                wire.Abort) residual
            ok (r9, nonces)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec hand_off.Share) (core.convert.FromSame wire.Abort)
              residual
          ok (r7, nonces)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec hand_off.Share) (core.convert.FromSame wire.Abort)
            residual
        ok (r5, nonces)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec hand_off.Share) (core.convert.FromSame wire.Abort)
          residual
      ok (r3, nonces)
  else ok (core.result.Result.Err wire.Abort.Rule, nonces)

end gyre_helped
