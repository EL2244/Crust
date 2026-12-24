-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.Profile
import Rust.FrazilLarge.Funs.View
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::coordinator::sums::append]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.append
  (out : alloc.vec.Vec Std.U8) (parts : Slice (Slice Std.U8))
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i1 ← «from» + 1#usize
    coordinator.sums.append out1 parts i1
  else ok out
partial_fixpoint

/-- [frazil_large::coordinator::sums::entry]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.entry
  (kind : Std.U8) («name» : view.Name) (rest : Slice (Slice Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v ← view.Name.bytes «name» 8#usize
  let s := alloc.vec.Vec.deref v
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  coordinator.sums.append ret1 rest 0#usize

/-- [frazil_large::coordinator::sums::xor]: loop body 1:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.sums.xor_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize messages j
    let i1 ← «at» + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let i4 ← lift (i3 ^^^ i2)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [frazil_large::coordinator::sums::xor]: loop 1:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.sums.xor_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.sums.xor_loop0_loop0.body messages «at» j
      iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::sums::xor]: loop body 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.sums.xor_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      coordinator.sums.xor_loop0_loop0 { start := 0#usize, «end» := len }
        messages «at» out j
    ok (cont (iter1, out1))

/-- [frazil_large::coordinator::sums::xor]: loop 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.sums.xor_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.sums.xor_loop0.body messages «at» len
      iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::sums::xor]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.xor
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let i := Slice.len messages
  coordinator.sums.xor_loop0 { start := 0#usize, «end» := i } messages «at» len
    out

/-- [frazil_large::coordinator::sums::residues]: loop body 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.sums.residues_loop.body
  (p : profile.Profile) (points : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (all : large_engine.base.Planes large_engine.base.Q Std.U32) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32) × Bool)
    ((large_engine.base.Planes large_engine.base.Q Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, good))
  | some j =>
    let v ← Slice.index_usize points j
    let s := alloc.vec.Vec.deref v
    let i ← profile.Profile.bundles p
    let r ← seed_engine.wire.take_residues s i
    match r with
    | core.result.Result.Ok values =>
      let (s1, plane_mut_back) ←
        large_engine.base.Planes.plane_mut
          large_engine.base.Q.Insts.Large_engineBaseBaseU32 all j
      let s2 := alloc.vec.Vec.deref values
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 s2
      let all1 := plane_mut_back s3
      ok (cont (iter1, all1, good))
    | core.result.Result.Err _ => ok (cont (iter1, all, false))

/-- [frazil_large::coordinator::sums::residues]: loop 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.sums.residues_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (points : Slice (alloc.vec.Vec Std.U8))
  (all : large_engine.base.Planes large_engine.base.Q Std.U32) (good : Bool) :
  Result ((large_engine.base.Planes large_engine.base.Q Std.U32) × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => coordinator.sums.residues_loop.body p points
      iter1 all1 good1)
    (iter, all, good)

/-- [frazil_large::coordinator::sums::residues]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.residues
  (p : profile.Profile) (points : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) :
  Result ((large_engine.base.Planes large_engine.base.Q Std.U32) × Bool)
  := do
  let i ← profile.Profile.bundles p
  let all ←
    large_engine.base.Planes.new
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 count i
  coordinator.sums.residues_loop { start := 0#usize, «end» := count } p points
    all true

/-- [frazil_large::coordinator::sums::response]: loop body 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.sums.response_loop0.body
  (t : large_engine.points.Terms) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let a ←
      large_engine.points.Terms.slot
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 t s
    let slots1 ← alloc.vec.Vec.push slots a
    ok (cont (iter1, slots1))

/-- [frazil_large::coordinator::sums::response]: loop 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.sums.response_loop0
  (iter : core.ops.range.Range Std.Usize) (t : large_engine.points.Terms)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, slots1) => coordinator.sums.response_loop0.body t iter1
      slots1)
    (iter, slots)

/-- [frazil_large::coordinator::sums::response]: loop body 1:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.sums.response_loop1.body
  (i : Std.Usize) (t : large_engine.points.Terms) (a : Array Std.Usize 2#usize)
  (i1 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (values : large_engine.base.Planes large_engine.base.Q Std.U32)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U32)
  (most : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, most))
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) z i2
    let i4 ←
      profile.Profile.turns
        {
          t := i,
          terms := t,
          panels := a,
          digits := i1,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        }
    let i5 ← i2 % i4
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 values i5
    let i6 ←
      profile.Profile.turns
        {
          t := i,
          terms := t,
          panels := a,
          digits := i1,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        }
    let i7 ← i2 / i6
    let i8 ← Slice.index_usize s i7
    let i9 ← mldsa.ring.add i3 i8
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) z
        i2
    let z1 := index_mut_back i9
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) z1 i2
    let i11 ← mldsa.ring.centre i10
    let i12 ← core.num.I32.unsigned_abs i11
    let most1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU32 most i12
    ok (cont (iter1, z1, most1))

/-- [frazil_large::coordinator::sums::response]: loop 1:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.sums.response_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (t : large_engine.points.Terms) (a : Array Std.Usize 2#usize)
  (i1 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (z : alloc.vec.Vec Std.U32) (most : Std.U32)
  (values : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, z1, most1) => coordinator.sums.response_loop1.body i t a i1 b
      b1 b2 b3 values iter1 z1 most1)
    (iter, z, most)

/-- [frazil_large::coordinator::sums::response]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.response
  (p : profile.Profile) (signers : Slice Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U8)) (e : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i ← large_engine.points.Terms.degree p.terms
  let count ← i + 1#usize
  let z ← alloc.slice.Slice.to_vec core.clone.CloneU32 e
  let (all, good) ← coordinator.sums.residues p points count
  if good
  then
    let i1 ← profile.Profile.turns p
    let slots ←
      coordinator.sums.response_loop0 { start := 0#usize, «end» := i1 } 
        p.terms (alloc.vec.Vec.new (Array Std.U64 8#usize))
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) signers
        { «end» := count }
    let v ← view.nodes large_engine.base.Q.Insts.Large_engineBaseBaseU32 p s
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref slots
    let weights ←
      large_engine.points.lagrange
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 s1 s2
    let s3 := alloc.vec.Vec.deref weights
    let m ←
      large_engine.points.expand
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 s3 count
    let values ←
      large_engine.base.Matrix.times
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 m all
    let i2 := alloc.vec.Vec.len z
    let (z1, most) ←
      coordinator.sums.response_loop1 { start := 0#usize, «end» := i2 } 
        p.t p.terms p.panels p.digits p.chain p.groups p.absent p.few z 0#u32
        values
    let i3 ← 1#u32 <<< 21#i32
    if most < i3
    then ok (some z1)
    else ok none
  else ok none

/-- [frazil_large::coordinator::sums::fit]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.fit
  (p : profile.Profile) (signers : Slice Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i ← large_engine.points.Terms.degree p.terms
  let count ← i + 1#usize
  let (all, good) ← coordinator.sums.residues p points p.t
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) signers { «end» := count }
  let v ← view.nodes large_engine.base.Q.Insts.Large_engineBaseBaseU32 p s
  let s1 := alloc.vec.Vec.deref v
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.Usize) signers
      { start := count }
  let v1 ← view.nodes large_engine.base.Q.Insts.Large_engineBaseBaseU32 p s2
  let s3 := alloc.vec.Vec.deref v1
  let weights ←
    large_engine.points.lagrange
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 s1 s3
  if good
  then
    let s4 := alloc.vec.Vec.deref weights
    let m ←
      large_engine.points.expand
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 s4 count
    let p1 ←
      large_engine.base.Planes.rows
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 all 0#usize count
    let p2 ←
      large_engine.base.Matrix.times
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 m p1
    let i1 ← profile.Profile.bundles p
    let i2 ← count * i1
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) all.data { start := i2 }
    alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.eq Global core.cmp.PartialEqU32
      p2.data s5
  else ok false

/-- [frazil_large::coordinator::sums::number]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.number
  (p : profile.Profile) (signers : Slice Std.Usize)
  (x : Slice (Array Std.U64 8#usize)) :
  Result Std.U64
  := do
  let i ← p.terms.f + 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) signers { «end» := i }
  let nodes ←
    view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p s
  let s1 := alloc.vec.Vec.deref nodes
  let a ←
    large_engine.points.Terms.slot
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p.terms 0#usize
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ a ]))
  let v ←
    large_engine.points.lagrange
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 s1 s2
  let s3 := alloc.vec.Vec.deref v
  let i1 := alloc.vec.Vec.len nodes
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U64 8#usize)) x { «end» := i1 }
  let a1 ← view.combine s3 s4
  view.trace a1

/-- [frazil_large::coordinator::sums::polynomial]: loop body 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.sums.polynomial_loop.body
  (x : Slice (Array Std.U64 8#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize x j
    let a1 ← view.put_point a
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [frazil_large::coordinator::sums::polynomial]: loop 0:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.sums.polynomial_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.sums.polynomial_loop.body x iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::sums::polynomial]:
    Source: 'frazil-large/src/coordinator/sums.rs' -/
def _root_.frazil_large.coordinator.sums.polynomial
  (p : profile.Profile) (signers : Slice Std.Usize)
  (x : Slice (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← p.terms.f + 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) signers { «end» := i }
  let nodes ←
    view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p s
  let s1 := alloc.vec.Vec.deref nodes
  let a ←
    large_engine.points.Terms.slot
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p.terms 0#usize
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ a ]))
  let «by» ←
    large_engine.points.lagrange
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 s1 s2
  let s3 := alloc.vec.Vec.deref «by»
  let i1 := alloc.vec.Vec.len nodes
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U64 8#usize)) x { «end» := i1 }
  let a1 ← view.combine s3 s4
  let a2 ← view.put_point a1
  let s5 ← lift (Array.to_slice a2)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
  coordinator.sums.polynomial_loop { start := 0#usize, «end» := p.terms.f } x
    out

end frazil_large
