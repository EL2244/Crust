-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.YedomaEngine.Funs.Sign
import Rust.YedomaEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::give::unflatten]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.unflatten_loop.body
  (flat : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let (a, index_mut_back) ← Slice.index_mut_usize «to» i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) flat { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let s3 := index_mut_back a1
    ok (cont (iter1, s3))

/-- [yedoma::give::unflatten]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.unflatten_loop
  (iter : core.ops.range.Range Std.Usize) (flat : Slice Std.U32)
  («to» : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, to1) => give.unflatten_loop.body flat iter1 to1)
    (iter, «to»)

/-- [yedoma::give::unflatten]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.unflatten
  (flat : Slice Std.U32) («to» : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len «to»
  give.unflatten_loop { start := 0#usize, «end» := i } flat «to»

/-- [yedoma::give::SIXTEENTH]
    Source: 'yedoma/src/give.rs' -/
@[global_simps, irreducible] def _root_.yedoma.give.SIXTEENTH : Std.U32 := 7856641#u32

/-- [yedoma::give::near]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.near
  (pool1 : pool.Pool) («at» : (Std.Usize × Std.Usize)) (part : Std.Usize) :
  Result items.Near
  := do
  if part = 0#usize
  then
    let (i, _) := «at»
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        pool1.attempts i
    ok a.low.near
  else
    if part = 1#usize
    then
      let (_, i) := «at»
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
          items.Part)) pool1.parts i
      ok h.item.near
    else
      let (i, _) := «at»
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pool.Attempt) pool1.attempts i
      ok a.fresh.near

/-- [yedoma::give::signed]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.signed_loop.body
  (points : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some k =>
    let i1 ← 256#usize * i
    let i2 ← i1 + k
    let i3 ← Slice.index_usize points i2
    let i4 ← lift (UScalar.hcast .I32 i3)
    let a ← Array.update «to» k i4
    ok (cont (iter1, a))

/-- [yedoma::give::signed]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.signed_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (i : Std.Usize) («to» : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, to1) => give.signed_loop.body points i iter1 to1)
    (iter, «to»)

/-- [yedoma::give::signed]:
    Source: 'yedoma/src/give.rs' -/
@[reducible]
def _root_.yedoma.give.signed
  (points : Slice Std.U32) (i : Std.Usize) («to» : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  give.signed_loop { start := 0#usize, «end» := 256#usize } points i «to»

/-- [yedoma::give::put_reduced]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.put_reduced_loop.body
  (sum : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (short : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    if short
    then
      let i ← Array.index_usize sum k
      let i1 ← lift (IScalar.hcast .U32 i)
      let i2 ← 49#u32 * seed_engine.fp.MOD
      let i3 ← lift (core.num.U32.wrapping_add i1 i2)
      let i4 ← seed_engine.fp.reduce i3
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1, true))
    else
      let i ← Array.index_usize sum k
      let i1 ← lift (IScalar.hcast .U32 i)
      let i2 ← 49#u32 * mldsa.ring.Q
      let i3 ← lift (core.num.U32.wrapping_add i1 i2)
      let i4 ← lift (UScalar.cast .U64 i3)
      let i5 ← mldsa.ring.reduce i4
      let out1 ← alloc.vec.Vec.push out i5
      ok (cont (iter1, out1, false))

/-- [yedoma::give::put_reduced]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.put_reduced_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (sum : Array Std.I32 256#usize) (short : Bool) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, short1) => give.put_reduced_loop.body sum iter1 out1
      short1)
    (iter, out, short)

/-- [yedoma::give::put_reduced]:
    Source: 'yedoma/src/give.rs' -/
@[reducible]
def _root_.yedoma.give.put_reduced
  (out : alloc.vec.Vec Std.U32) (sum : Array Std.I32 256#usize) (short : Bool)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  give.put_reduced_loop { start := 0#usize, «end» := 256#usize } out sum short

/-- [yedoma::give::times]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.times_loop.body
  (c : Array Std.U32 256#usize) (points : Slice Std.U32) (short : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (s : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (Array Std.I32 256#usize)) ((alloc.vec.Vec Std.U32) × (Array
    Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, s))
  | some i =>
    let s1 ← give.signed points i s
    let sum ← mldsa.ring.challenge_times c s1
    let out1 ← give.put_reduced out sum short
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes) sum
    ok (cont (iter1, out1, s1))

/-- [yedoma::give::times]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.times_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (points : Slice Std.U32) (short : Bool) (out : alloc.vec.Vec Std.U32)
  (s : Array Std.I32 256#usize) :
  Result ((alloc.vec.Vec Std.U32) × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1, s1) => give.times_loop.body c points short iter1 out1
      s1)
    (iter, out, s)

/-- [yedoma::give::times]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.times
  (c : Array Std.U32 256#usize) (points : Slice Std.U32) (short : Bool) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let s := Array.repeat 256#usize 0#i32
  let i1 := Slice.len points
  let i2 ← i1 / 256#usize
  let (out1, s1) ←
    give.times_loop { start := 0#usize, «end» := i2 } c points short out s
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) s1
  ok out1

/-- [yedoma::give::add_lane]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.add_lane_loop.body
  («to» : Std.Usize) (source : Slice Std.U64) («from» : Std.Usize)
  (a : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (target : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done target)
  | some c =>
    let i ← c * b
    let i1 ← «from» / 64#usize
    let i2 ← i + i1
    let i3 ← Slice.index_usize source i2
    let i4 ← «from» % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← «to» % 64#usize
    let i8 ← i6 <<< i7
    let i9 ← c * a
    let i10 ← «to» / 64#usize
    let i11 ← i9 + i10
    let i12 ← Slice.index_usize target i11
    let i13 ← lift (i12 ^^^ i8)
    let s ← Slice.update target i11 i13
    ok (cont (iter1, s))

/-- [yedoma::give::add_lane]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.add_lane_loop
  (iter : core.ops.range.Range Std.Usize) (target : Slice Std.U64)
  («to» : Std.Usize) (source : Slice Std.U64) («from» : Std.Usize)
  (a : Std.Usize) (b : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, target1) => give.add_lane_loop.body «to» source «from» a b
      iter1 target1)
    (iter, target)

/-- [yedoma::give::add_lane]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.add_lane
  (m : Std.Usize) (target : Slice Std.U64) («to» : Std.Usize)
  (source : Slice Std.U64) («from» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len target
  let a ← i / m
  let i1 := Slice.len source
  let b ← i1 / m
  give.add_lane_loop { start := 0#usize, «end» := m } target «to» source «from»
    a b

/-- [yedoma::give::add_set]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.add_set_loop.body
  (m : Std.Usize) («to» : Std.Usize) (source : Slice Std.U64) (set : Std.U64)
  (slots : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (target : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done target)
  | some l =>
    let i ← set >>> l
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let i2 ← slots * l
      let i3 ← i2 + j
      let target1 ← give.add_lane m target «to» source i3
      ok (cont (iter1, target1))
    else ok (cont (iter1, target))

/-- [yedoma::give::add_set]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.add_set_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (target : Slice Std.U64) («to» : Std.Usize) (source : Slice Std.U64)
  (set : Std.U64) (slots : Std.Usize) (j : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, target1) => give.add_set_loop.body m «to» source set slots j
      iter1 target1)
    (iter, target)

/-- [yedoma::give::add_set]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.add_set
  (m : Std.Usize) (target : Slice Std.U64) («to» : Std.Usize)
  (source : Slice Std.U64) (p : (Std.U64 × Std.Usize)) (slots : Std.Usize)
  (j : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let (set, count1) := p
  give.add_set_loop { start := 0#usize, «end» := count1 } m target «to» source
    set slots j

/-- [yedoma::give::factors]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.factors_loop.body
  (m : Std.Usize) (near : items.Near) (v : alloc.vec.Vec (Std.Usize × Std.U32))
  (side : Std.Usize) (slots : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (h, row) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.U32)) v i
    if side = 0#usize
    then
      let i1 ← slots * i
      let i2 ← i1 + j
      let s := alloc.vec.Vec.deref near.high
      let i3 ← slots * h
      let i4 ← i3 + j
      let out1 ← give.add_lane m out i2 s i4
      ok (cont (iter1, out1))
    else
      let i1 ← slots * i
      let i2 ← i1 + j
      let s := alloc.vec.Vec.deref near.low
      let i3 ← lift (UScalar.cast .U64 row)
      let out1 ← give.add_set m out i2 s (i3, profile.LOW_ENTRIES) slots j
      ok (cont (iter1, out1))

/-- [yedoma::give::factors]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.factors_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (out : Slice Std.U64)
  (near : items.Near) (v : alloc.vec.Vec (Std.Usize × Std.U32))
  (side : Std.Usize) (slots : Std.Usize) (j : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => give.factors_loop.body m near v side slots j iter1
      out1)
    (iter, out)

/-- [yedoma::give::factors]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.factors
  (m : Std.Usize) (out : Slice Std.U64) (near : items.Near)
  (table : count.Table) (side : Std.Usize) (slots : Std.Usize) (j : Std.Usize)
  :
  Result (Slice Std.U64)
  := do
  let i := alloc.vec.Vec.len table.rows
  give.factors_loop { start := 0#usize, «end» := i } m out near table.rows side
    slots j

/-- [yedoma::give::mark]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.mark_loop.body
  (m : Std.Usize) (near : items.Near) (v : Slice Std.U32) (side : Std.Usize)
  (slots : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize v j
    let table ← count.table i
    if side = 2#usize
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s1 := alloc.vec.Vec.deref near.high
      let s2 ← give.add_set m s j s1 (table.full, profile.HIGH_ENTRIES) slots j
      let out1 := deref_mut_back s2
      ok (cont (iter1, out1))
    else
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s1 ← give.factors m s near table side slots j
      let out1 := deref_mut_back s1
      ok (cont (iter1, out1))

/-- [yedoma::give::mark]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.mark_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (near : items.Near)
  (v : Slice Std.U32) (side : Std.Usize) (slots : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => give.mark_loop.body m near v side slots iter1 out1)
    (iter, out)

/-- [yedoma::give::mark]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.mark
  (m : Std.Usize) (near : items.Near) (v : Slice Std.U32) (side : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let slots := Slice.len v
  let (near1, out) ←
    if side = 2#usize
    then
      do
      let out1 ← alloc.vec.CloneVec.clone core.clone.CloneU64 near.lambda
      ok (near, out1)
    else
      do
      let i ← 3#usize * slots
      let i1 ← core.num.Usize.div_ceil i 64#usize
      let i2 ← m * i1
      let out1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
      ok (near, out1)
  give.mark_loop { start := 0#usize, «end» := slots } m near1 v side slots out

/-- [yedoma::give::nonce]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.nonce
  (t : sign.Try) (pool1 : pool.Pool) («at» : (Std.Usize × Std.Usize))
  (slot : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let y ← alloc.vec.from_elem core.clone.CloneU32 0#u32 sign.NONCE
  let i ← Array.index_usize t.facts.long 0#usize
  let (pool2, at1, y1) ←
    if i = slot
    then
      do
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U32) y { «end» := 768#usize }
      let (_, i1) := «at»
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
          items.Part)) pool1.parts i1
      let s1 := alloc.vec.Vec.deref h.item.y
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
      let y2 := index_mut_back s2
      ok (pool1, «at», y2)
    else ok (pool1, «at», y)
  let i1 ← Array.index_usize t.facts.long 1#usize
  if i1 = slot
  then
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) y1 { start := 768#usize }
    let (i2, _) := at1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        pool2.attempts i2
    let s1 := alloc.vec.Vec.deref a.fresh.y
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    ok (index_mut_back s2)
  else ok y1

/-- [yedoma::give::low_shift]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.low_shift
  (share : key.Share) (t : sign.Try) (slot : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  if slot = 0#usize
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) share.long { start := sign.NONCE }
    give.times t.c s false
  else alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.LOW

/-- [yedoma::give::less]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.less_loop.body
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← Slice.index_usize out n
    let i1 ← n / 256#usize
    let i2 ← n % 256#usize
    let a ← Array.index_usize w i1
    let i3 ← Array.index_usize a i2
    let i4 ← mldsa.ring.sub i i3
    let s ← Slice.update out n i4
    ok (cont (iter1, s))

/-- [yedoma::give::less]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.less_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (w : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => give.less_loop.body w iter1 out1)
    (iter, out)

/-- [yedoma::give::less]:
    Source: 'yedoma/src/give.rs' -/
@[reducible]
def _root_.yedoma.give.less
  (out : Slice Std.U32) (w : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Slice Std.U32)
  := do
  give.less_loop { start := 0#usize, «end» := profile.LOW } out w

/-- [yedoma::give::add_gate]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.add_gate_loop.body
  (w1 : Array (Array Std.U32 256#usize) 6#usize) (gate : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← mldsa.ring.Q - 1#u32
    let i1 ← i / 2#u32
    let i2 ← n / 256#usize
    let i3 ← n % 256#usize
    let a ← Array.index_usize w1 i2
    let i4 ← Array.index_usize a i3
    let i5 ← i1 - i4
    let «public» ← mldsa.ring.mul i5 give.SIXTEENTH
    let i6 ← Slice.index_usize out n
    let i7 ← Slice.index_usize gate n
    let i8 ← mldsa.ring.add i7 «public»
    let i9 ← mldsa.ring.add i6 i8
    let s ← Slice.update out n i9
    ok (cont (iter1, s))

/-- [yedoma::give::add_gate]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.add_gate_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) (gate : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => give.add_gate_loop.body w1 gate iter1 out1)
    (iter, out)

/-- [yedoma::give::add_gate]:
    Source: 'yedoma/src/give.rs' -/
@[reducible]
def _root_.yedoma.give.add_gate
  (out : Slice Std.U32) (w1 : Array (Array Std.U32 256#usize) 6#usize)
  (gate : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  give.add_gate_loop { start := 0#usize, «end» := profile.LOW } out w1 gate

/-- [yedoma::give::low]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.low
  (share : key.Share) (t : sign.Try) (pool1 : pool.Pool)
  («at» : (Std.Usize × Std.Usize)) (gate : Slice Std.U32) (slot : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let y ← give.nonce t pool1 «at» slot
  let a := Array.repeat 256#usize 0#u32
  let polys := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize 0#u32
  let w := Array.repeat 6#usize a1
  let s := alloc.vec.Vec.deref y
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut polys)
  let s2 ← give.unflatten s s1
  let polys1 := to_slice_mut_back s2
  let s3 ← lift (Array.to_slice polys1)
  let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut w)
  let s5 ← mldsa.ring.Matrix.times share.group.a s3 s4
  let out ← give.low_shift share t slot
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let w1 := to_slice_mut_back1 s5
  let s7 ← give.less s6 w1
  let out1 ←
    if slot = 0#usize
    then
      do
      let out2 := deref_mut_back s7
      let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out2)
      let s9 ← give.add_gate s8 t.w1 gate
      ok (deref_mut_back1 s9)
    else ok (deref_mut_back s7)
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) y
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) polys1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w1
  ok out1

/-- [yedoma::give::release]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.release_loop.body
  (shift : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out n
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) shift
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v n
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out n
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [yedoma::give::release]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.release_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (shift : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => give.release_loop.body shift iter1 out1)
    (iter, out)

/-- [yedoma::give::release]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.release
  (share : key.Share) (t : sign.Try) (pool1 : pool.Pool)
  («at» : (Std.Usize × Std.Usize)) (slot : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← give.nonce t pool1 «at» slot
  if slot = 0#usize
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) share.long { «end» := sign.NONCE }
    let v ← give.times t.c s false
    let shift ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    give.release_loop { start := 0#usize, «end» := sign.NONCE } out shift
  else ok out

/-- [yedoma::give::top]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.top_loop.body
  (planes : Slice Std.U64) («from» : Std.Usize) (count1 : Std.Usize)
  (words : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * words
    let i1 ← c + 1#usize
    let i2 ← i1 * words
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i, «end» := i2 }
    let i3 ← c * each
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) planes
        { start := i3 }
    let s2 ← seed_engine.wire.copy_bits s 0#usize s1 «from» count1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [yedoma::give::top]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.top_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  («from» : Std.Usize) (count1 : Std.Usize) (words : Std.Usize)
  (each : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => give.top_loop.body planes «from» count1 words each
      iter1 out1)
    (iter, out)

/-- [yedoma::give::top]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.top
  (m : Std.Usize) (planes : Slice Std.U64) («from» : Std.Usize)
  (count1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let words ← core.num.Usize.div_ceil count1 64#usize
  let i := Slice.len planes
  let each ← i / m
  let i1 ← m * words
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  give.top_loop { start := 0#usize, «end» := m } planes «from» count1 words
    each out

/-- [yedoma::give::shifts]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.shifts
  (c : Array Std.U32 256#usize) (key1 : Slice Std.U32) (part : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let «from» ←
    Array.index_usize (Array.make 3#usize [ sign.NONCE, 0#usize, 768#usize ])
      part
  let i ← sign.NONCE + profile.LOW
  let «to» ←
    Array.index_usize (Array.make 3#usize [ i, 768#usize, sign.NONCE ]) part
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) key1 { start := «from», «end» := «to» }
  give.times c s true

/-- [yedoma::give::inner]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.inner_loop.body
  (b : Slice Std.U32) (held : Slice Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k / size
    let i1 ← Slice.index_usize held i
    let i2 ← size * i1
    let i3 ← k % size
    let i4 ← i2 + i3
    let i5 ← Slice.index_usize b i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [yedoma::give::inner]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.inner_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U32)
  (held : Slice Std.Usize) (size : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => give.inner_loop.body b held size iter1 out1)
    (iter, out)

/-- [yedoma::give::inner]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.inner
  (b : Slice Std.U32) (held : Slice Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len held
  let i1 ← size * i
  let out := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 := Slice.len held
  let i3 ← size * i2
  give.inner_loop { start := 0#usize, «end» := i3 } b held size out

/-- [yedoma::give::outer]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.outer_loop.body
  (a : Slice Std.U32) (held : Slice Std.Usize) (rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := Slice.len held
    let i1 ← k % i
    let i2 ← Slice.index_usize held i1
    let i3 ← rows * i2
    let i4 := Slice.len held
    let i5 ← k / i4
    let i6 ← i3 + i5
    let i7 ← Slice.index_usize a i6
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1))

/-- [yedoma::give::outer]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.outer_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (held : Slice Std.Usize) (rows : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => give.outer_loop.body a held rows iter1 out1)
    (iter, out)

/-- [yedoma::give::outer]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.outer
  (a : Slice Std.U32) (held : Slice Std.Usize) (rows : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len held
  let i1 ← rows * i
  let out := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 := Slice.len held
  let i3 ← rows * i2
  give.outer_loop { start := 0#usize, «end» := i3 } a held rows out

/-- [yedoma::give::gather]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.gather_loop.body
  (values : Slice Std.U32) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize places k
    let i1 ← Slice.index_usize values i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [yedoma::give::gather]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.gather_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (places : Slice Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => give.gather_loop.body values places iter1 out1)
    (iter, out)

/-- [yedoma::give::gather]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.gather
  (values : Slice Std.U32) (places : Slice Std.Usize) («from» : Std.Usize)
  (count1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 count1
  let i ← «from» + count1
  give.gather_loop { start := «from», «end» := i } values places out

/-- [yedoma::give::band]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.band
  (count1 : count.Count) (gate : Slice Std.U32) («from» : Std.Usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  match count1 with
  | count.Count.Closed => ok (alloc.vec.Vec.new Std.U32)
  | count.Count.Decided => ok (alloc.vec.Vec.new Std.U32)
  | count.Count.Band _ doubt =>
    let s := alloc.vec.Vec.deref doubt
    give.gather gate s «from» len

/-- [yedoma::give::bits]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.bits
  (m : Std.Usize) (script : sign.Script) (pool1 : pool.Pool)
  (places : Slice (Std.Usize × Std.Usize)) (what : sign.Want) :
  Result (Option (alloc.vec.Vec Std.U64))
  := do
  match what with
  | sign.Want.Top a s «from» count1 =>
    let (i, _) ← Slice.index_usize places a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        pool1.attempts i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) a1.low.w1 s
    let s1 := alloc.vec.Vec.deref v
    let v1 ← give.top m s1 «from» count1
    ok (some v1)
  | sign.Want.Shifts _ _ _ => ok none
  | sign.Want.Inner _ _ _ => ok none
  | sign.Want.Outer _ _ _ => ok none
  | sign.Want.Masks _ _ _ => ok none
  | sign.Want.Mark a part side =>
    let p ← Slice.index_usize places a
    let n ← give.near pool1 p part
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        script.tries a
    let p1 ← Array.index_usize t.parts part
    let s := alloc.vec.Vec.deref p1.v
    let v ← give.mark m n s side
    ok (some v)
  | sign.Want.Low _ _ _ _ => ok none
  | sign.Want.Band _ _ => ok none
  | sign.Want.Release _ _ _ _ => ok none

/-- [yedoma::give::short]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.short
  (share : key.Share) (script : sign.Script) (pool1 : pool.Pool)
  (places : Slice (Std.Usize × Std.Usize)) (what : sign.Want) :
  Result (alloc.vec.Vec Std.U32)
  := do
  match what with
  | sign.Want.Top _ _ _ _ => ok (alloc.vec.Vec.new Std.U32)
  | sign.Want.Shifts a part s =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        script.tries a
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) share.short s
    let s1 := alloc.vec.Vec.deref v
    give.shifts t.c s1 part
  | sign.Want.Inner a part s =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        script.tries a
    let held ← sign.Facts.held_in t.facts share.group.profile part s
    let p ← Slice.index_usize places a
    let n ← give.near pool1 p part
    let s1 := alloc.vec.Vec.deref n.b
    let s2 := alloc.vec.Vec.deref held
    let k ← Array.index_usize sign.PARTS part
    let s3 ← profile.Kind.shape k
    let i ← 1#usize <<< s3.inner
    give.inner s1 s2 i
  | sign.Want.Outer a part s =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        script.tries a
    let held ← sign.Facts.held_in t.facts share.group.profile part s
    let p ← Slice.index_usize places a
    let n ← give.near pool1 p part
    let s1 := alloc.vec.Vec.deref n.a
    let s2 := alloc.vec.Vec.deref held
    let k ← Array.index_usize sign.PARTS part
    let s3 ← profile.Kind.shape k
    let i ← profile.Shape.rows s3
    give.outer s1 s2 i
  | sign.Want.Masks a part s =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        script.tries a
    let held ← sign.Facts.held_in t.facts share.group.profile part s
    let p ← Slice.index_usize places a
    let n ← give.near pool1 p part
    let s1 := alloc.vec.Vec.deref n.zeta
    let s2 := alloc.vec.Vec.deref held
    let i := alloc.vec.Vec.len held
    give.gather s1 s2 0#usize i
  | sign.Want.Mark _ _ _ => ok (alloc.vec.Vec.new Std.U32)
  | sign.Want.Low _ _ _ _ => ok (alloc.vec.Vec.new Std.U32)
  | sign.Want.Band _ _ => ok (alloc.vec.Vec.new Std.U32)
  | sign.Want.Release _ _ _ _ => ok (alloc.vec.Vec.new Std.U32)

/-- [yedoma::give::residues]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.residues
  (share : key.Share) (script : sign.Script) (pool1 : pool.Pool)
  (places : Slice (Std.Usize × Std.Usize)) (gate : Slice Std.U32)
  (what : sign.Want) (whole : Slice (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec Std.U32) × (Slice (alloc.vec.Vec Std.U32)))
  := do
  match what with
  | sign.Want.Top _ _ _ _ =>
    let v ← give.short share script pool1 places what
    ok (v, whole)
  | sign.Want.Shifts _ _ _ =>
    let v ← give.short share script pool1 places what
    ok (v, whole)
  | sign.Want.Inner _ _ _ =>
    let v ← give.short share script pool1 places what
    ok (v, whole)
  | sign.Want.Outer _ _ _ =>
    let v ← give.short share script pool1 places what
    ok (v, whole)
  | sign.Want.Masks _ _ _ =>
    let v ← give.short share script pool1 places what
    ok (v, whole)
  | sign.Want.Mark _ _ _ =>
    let v ← give.short share script pool1 places what
    ok (v, whole)
  | sign.Want.Low a s «from» count1 =>
    let v ← Slice.index_usize whole s
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
          script.tries a
      let p ← Slice.index_usize places a
      let v1 ← give.low share t pool1 p gate s
      let (v2, index_mut_back) ← Slice.index_mut_usize whole s
      let whole1 := index_mut_back v2
      let whole2 ← Slice.update whole1 s v1
      let v3 ← Slice.index_usize whole2 s
      let i ← «from» + count1
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v3 { start := «from», «end» := i }
      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
      ok (v4, whole2)
    else
      let v1 ← Slice.index_usize whole s
      let i ← «from» + count1
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v1 { start := «from», «end» := i }
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
      ok (v2, whole)
  | sign.Want.Band «from» count1 =>
    let v ← give.band script.count gate «from» count1
    ok (v, whole)
  | sign.Want.Release a s «from» count1 =>
    let v ← Slice.index_usize whole s
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
          script.tries a
      let p ← Slice.index_usize places a
      let v1 ← give.release share t pool1 p s
      let (v2, index_mut_back) ← Slice.index_mut_usize whole s
      let whole1 := index_mut_back v2
      let whole2 ← Slice.update whole1 s v1
      let v3 ← Slice.index_usize whole2 s
      let i ← «from» + count1
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v3 { start := «from», «end» := i }
      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
      ok (v4, whole2)
    else
      let v1 ← Slice.index_usize whole s
      let i ← «from» + count1
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v1 { start := «from», «end» := i }
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
      ok (v2, whole)

/-- [yedoma::give::give_one]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.give_one
  (share : key.Share) (m : Std.Usize) (script : sign.Script)
  (pool1 : pool.Pool) (places : Slice (Std.Usize × Std.Usize))
  (gate : Slice Std.U32) (i : Std.Usize)
  (whole : Slice (alloc.vec.Vec Std.U32)) (run : seed_engine.run.Run) :
  Result ((Slice (alloc.vec.Vec Std.U32)) × seed_engine.run.Run)
  := do
  let (w, what) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × sign.Want)) script.wants i
  let o ← give.bits m script pool1 places what
  match o with
  | none =>
    let (v, whole1) ← give.residues share script pool1 places gate what whole
    let run1 ← seed_engine.run.Run.give_residues run w v
    ok (whole1, run1)
  | some planes =>
    let run1 ← seed_engine.run.Run.give_bits run w planes
    ok (whole, run1)

/-- [yedoma::give::room]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.room
  (share : key.Share) (script : sign.Script) :
  Result (Std.Usize × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U32))))
  := do
  let i := alloc.vec.Vec.len script.wants
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
      (alloc.vec.Vec.new Std.U32) share.group.profile.slots
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  ok (i, z)

/-- [yedoma::give::give]: loop body 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop_body]
def _root_.yedoma.give.give_loop.body
  (share : key.Share) (m : Std.Usize) (script : sign.Script)
  (pool1 : pool.Pool) (places : Slice (Std.Usize × Std.Usize))
  (gate : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (run : seed_engine.run.Run)
  (whole : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) whole
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (s1, run1) ← give.give_one share m script pool1 places gate i s run
    let v1 := deref_mut_back1 s1
    let whole1 := deref_mut_back v1
    ok (cont (iter1, run1, whole1))

/-- [yedoma::give::give]: loop 0:
    Source: 'yedoma/src/give.rs' -/
@[rust_loop]
def _root_.yedoma.give.give_loop
  (iter : core.ops.range.Range Std.Usize) (share : key.Share) (m : Std.Usize)
  (script : sign.Script) (pool1 : pool.Pool)
  (places : Slice (Std.Usize × Std.Usize)) (gate : Slice Std.U32)
  (run : seed_engine.run.Run)
  (whole : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, whole1) => give.give_loop.body share m script pool1
      places gate iter1 run1 whole1)
    (iter, run, whole)

/-- [yedoma::give::give]:
    Source: 'yedoma/src/give.rs' -/
def _root_.yedoma.give.give
  (share : key.Share) (m : Std.Usize) (script : sign.Script)
  (pool1 : pool.Pool) (places : Slice (Std.Usize × Std.Usize))
  (gate : Slice Std.U32) (run : seed_engine.run.Run) :
  Result seed_engine.run.Run
  := do
  let (count1, whole) ← give.room share script
  give.give_loop { start := 0#usize, «end» := count1 } share m script pool1
    places gate run whole

end yedoma
