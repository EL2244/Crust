-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Decode
import Rust.Freshet.Funs.PrepareLabel
import Rust.Freshet.Funs.PrepareShape
import Rust.Freshet.Funs.PrepareValues
import Rust.Freshet.Funs.Setting
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::new]: loop body 1:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.spares.Slots.new_loop0_loop0.body
  (slots : Slice Std.U32) (l : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (gaps : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gaps)
  | some s =>
    let i ← Slice.index_usize slots s
    let i1 ← mldsa.ring.sub l i
    let gaps1 ← mldsa.ring.mul gaps i1
    ok (cont (iter1, gaps1))

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::new]: loop 1:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop]
def _root_.freshet.prepare.spares.Slots.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : Slice Std.U32) (l : Std.U32)
  (gaps : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, gaps1) => prepare.spares.Slots.new_loop0_loop0.body slots l
      iter1 gaps1)
    (iter, gaps)

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::new]: loop body 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.spares.Slots.new_loop0.body
  (slots : Slice Std.U32) (iter : core.ops.range.Range Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (v, v1))
  | some l =>
    let i := Slice.len slots
    let gaps ←
      prepare.spares.Slots.new_loop0_loop0 { start := 0#usize, «end» := i }
        slots l 1#u32
    let v2 ← range_keys.share.lagrange slots l
    let v3 ← alloc.vec.Vec.push v v2
    let i1 ← range_keys.share.inverse gaps
    let v4 ← alloc.vec.Vec.push v1 i1
    ok (cont (iter1, v3, v4))

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::new]: loop 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop]
def _root_.freshet.prepare.spares.Slots.new_loop0
  (iter : core.ops.range.Range Std.U32) (slots : Slice Std.U32)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v2, v3) => prepare.spares.Slots.new_loop0.body slots iter1 v2
      v3)
    (iter, v, v1)

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::new]:
    Source: 'freshet/src/prepare/spares.rs' -/
def _root_.freshet.prepare.spares.Slots.new
  (group : prepare.shape.Group) : Result prepare.spares.Slots := do
  let v ← prepare.shape.Group.high_base group 1#usize
  let slots ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      v { «end» := group.setting.slots }
  let i ← lift (UScalar.cast .U32 group.setting.n)
  let i1 ← i + 1#u32
  let (v1, v2) ←
    prepare.spares.Slots.new_loop0 { start := 1#u32, «end» := i1 } slots
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)) (alloc.vec.Vec.new Std.U32)
  ok { weights := v1, scale := v2 }

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::sift]: loop body 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.spares.Slots.sift_loop0.body
  (self : prepare.spares.Slots) (x : Slice Std.U32) (y : Slice Std.U32)
  (slots : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some j =>
    let i ← Slice.index_usize x j
    let i1 ← lift (UScalar.cast .Usize i)
    let l ← i1 - 1#usize
    let i2 ← Slice.index_usize y j
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) self.weights l
    let s := alloc.vec.Vec.deref v
    let i3 ← range_keys.share.inner slots s
    let i4 ← mldsa.ring.sub i2 i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.scale l
    let i6 ← mldsa.ring.mul i4 i5
    let rest1 ← alloc.vec.Vec.push rest i6
    ok (cont (iter1, rest1))

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::sift]: loop 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop]
def _root_.freshet.prepare.spares.Slots.sift_loop0
  (iter : core.ops.range.Range Std.Usize) (self : prepare.spares.Slots)
  (x : Slice Std.U32) (y : Slice Std.U32) (slots : Slice Std.U32)
  (rest : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, rest1) => prepare.spares.Slots.sift_loop0.body self x y slots
      iter1 rest1)
    (iter, rest)

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::sift]: loop body 1:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.spares.Slots.sift_loop1.body
  (x : Slice Std.U32) (rest : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (fits : Slice Bool)
  (found : Option (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool) ×
    (Option (alloc.vec.Vec Std.U32))) (Slice Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some j =>
    match found with
    | none => let s ← Slice.update fits j false
              ok (cont (iter1, s, none))
    | some p =>
      let b ← Slice.index_usize fits j
      let b1 : Bool ←
        if b
        then
          do
          let s := alloc.vec.Vec.deref p
          let i ← Slice.index_usize x j
          let i1 ← decode.evaluate s i
          let i2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
              rest j
          ok (i1 = i2)
        else ok false
      let s ← Slice.update fits j b1
      ok (cont (iter1, s, found))

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::sift]: loop 1:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop]
def _root_.freshet.prepare.spares.Slots.sift_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (fits : Slice Bool) (rest : alloc.vec.Vec Std.U32)
  (found : Option (alloc.vec.Vec Std.U32)) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, fits1, found1) => prepare.spares.Slots.sift_loop1.body x rest
      iter1 fits1 found1)
    (iter, fits, found)

/-- [freshet::prepare::spares::{freshet::prepare::spares::Slots}::sift]:
    Source: 'freshet/src/prepare/spares.rs' -/
def _root_.freshet.prepare.spares.Slots.sift
  (self : prepare.spares.Slots) (group : prepare.shape.Group)
  (x : Slice Std.U32) (y : Slice Std.U32) (slots : Slice Std.U32)
  (fits : Slice Bool) :
  Result (Slice Bool)
  := do
  let i := Slice.len x
  let rest ←
    prepare.spares.Slots.sift_loop0 { start := 0#usize, «end» := i } self x y
      slots (alloc.vec.Vec.new Std.U32)
  let s := alloc.vec.Vec.deref rest
  let i1 ← group.setting.f - 1#usize
  let found ← decode.nearest group.setting x s i1
  let i2 := Slice.len x
  prepare.spares.Slots.sift_loop1 { start := 0#usize, «end» := i2 } x fits rest
    found

/-- [freshet::prepare::spares::sums]: loop body 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.spares.sums_loop.body
  (group : prepare.shape.Group) (values : Slice Std.U32)
  (weights : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← prepare.shape.Group.width group
    let i1 := Slice.len values
    let i2 ← prepare.shape.Group.width group
    let i3 ← prepare.values.weight_count i1 i2
    let i4 ← i3 * r
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) weights
        { start := i4 }
    let i5 ← prepare.values.score values i s
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [freshet::prepare::spares::sums]: loop 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop]
def _root_.freshet.prepare.spares.sums_loop
  (iter : core.ops.range.Range Std.Usize) (group : prepare.shape.Group)
  (values : Slice Std.U32) (weights : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.spares.sums_loop.body group values weights
      iter1 out1)
    (iter, out)

/-- [freshet::prepare::spares::sums]:
    Source: 'freshet/src/prepare/spares.rs' -/
@[reducible]
def _root_.freshet.prepare.spares.sums
  (group : prepare.shape.Group) (values : Slice Std.U32)
  (weights : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  prepare.spares.sums_loop
    { start := 0#usize, «end» := prepare.shape.SPOT_TESTS } group values
    weights out

/-- [freshet::prepare::spares::weights]:
    Source: 'freshet/src/prepare/spares.rs' -/
def _root_.freshet.prepare.spares.weights
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (deal : Array Std.U8 64#usize) (dealer1 : Std.U8) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← prepare.shape.Group.width group
  let i1 ← prepare.shape.Shape.spares shape
  let i2 ← i * i1
  let i3 ← prepare.shape.Group.width group
  let i4 ← prepare.values.weight_count i2 i3
  let i5 ← prepare.shape.SPOT_TESTS * i4
  prepare.label.spot deal dealer1 i5

/-- [freshet::prepare::spares::shown]: loop body 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.spares.shown_loop.body
  (s : setting.Setting) (m : members.Members) (b : nilas.list.Basis)
  (pair : Slice Std.U8) (spare : Slice Std.Usize) (showing : Slice Std.U8)
  (head : Std.Usize) (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U32)) (Bool × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, points))
  | some j =>
    let i ← each * j
    let i1 ← head + i
    let i2 ← j + 1#usize
    let i3 ← each * i2
    let i4 ← head + i3
    let part ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) showing { start := i1, «end» := i4 }
    let good1 : Bool ←
      if good
      then
        do
        let a ← prepare.label.leaf pair part
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
        let i5 ← Slice.index_usize spare j
        let i6 ← prepare.shape.LEAF_LEN * i5
        let i7 ← Slice.index_usize spare j
        let i8 ← i7 + 1#usize
        let i9 ← prepare.shape.LEAF_LEN * i8
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) showing
            { start := i6, «end» := i9 }
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
      else ok false
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
        { start := 32#usize }
    let i5 ←
      prepare.shape.Group.width { setting := s, members := m, basis := b }
    let r ← range_keys.wire.get_values s1 i5
    match r with
    | core.result.Result.Ok values =>
      let s2 := alloc.vec.Vec.deref values
      let points1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points s2
      ok (cont (iter1, good1, points1))
    | core.result.Result.Err _ => ok (cont (iter1, false, points))

/-- [freshet::prepare::spares::shown]: loop 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop]
def _root_.freshet.prepare.spares.shown_loop
  (iter : core.ops.range.Range Std.Usize) (s : setting.Setting)
  (m : members.Members) (b : nilas.list.Basis) (pair : Slice Std.U8)
  (spare : Slice Std.Usize) (showing : Slice Std.U8) (head : Std.Usize)
  (each : Std.Usize) (good : Bool) (points : alloc.vec.Vec Std.U32) :
  Result (Bool × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, good1, points1) => prepare.spares.shown_loop.body s m b pair
      spare showing head each iter1 good1 points1)
    (iter, good, points)

/-- [freshet::prepare::spares::shown]:
    Source: 'freshet/src/prepare/spares.rs' -/
def _root_.freshet.prepare.spares.shown
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (pair : Slice Std.U8) (root : Slice Std.U8) (spare : Slice Std.Usize)
  (showing : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i ← prepare.shape.Shape.lots shape group
  let head ← prepare.shape.LEAF_LEN * i
  let i1 ← setting.Setting.share_len group.setting
  let each ← 32#usize + i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) showing { «end» := head }
  let a ← prepare.label.root s
  let good ←
    Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8 a root
  let i2 := Slice.len spare
  let (good1, points) ←
    prepare.spares.shown_loop { start := 0#usize, «end» := i2 } group.setting
      group.members group.basis pair spare showing head each good
      (alloc.vec.Vec.new Std.U32)
  if good1
  then ok (some points)
  else ok none

/-- [freshet::prepare::spares::gather]: loop body 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.spares.gather_loop.body
  (group : prepare.shape.Group) (high : Slice Std.U32) (lots : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← prepare.shape.Group.width group
    let i1 ← Slice.index_usize lots j
    let i2 ← i * i1
    let i3 ← prepare.shape.Group.width group
    let i4 ← Slice.index_usize lots j
    let i5 ← i4 + 1#usize
    let i6 ← i3 * i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) high { start := i2, «end» := i6 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [freshet::prepare::spares::gather]: loop 0:
    Source: 'freshet/src/prepare/spares.rs' -/
@[rust_loop]
def _root_.freshet.prepare.spares.gather_loop
  (iter : core.ops.range.Range Std.Usize) (group : prepare.shape.Group)
  (high : Slice Std.U32) (lots : Slice Std.Usize) (out : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.spares.gather_loop.body group high lots iter1
      out1)
    (iter, out)

/-- [freshet::prepare::spares::gather]:
    Source: 'freshet/src/prepare/spares.rs' -/
def _root_.freshet.prepare.spares.gather
  (group : prepare.shape.Group) (high : Slice Std.U32) (lots : Slice Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← prepare.shape.Group.width group
  let i1 := Slice.len lots
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U32 i2
  let i3 := Slice.len lots
  prepare.spares.gather_loop { start := 0#usize, «end» := i3 } group high lots
    out

end freshet
