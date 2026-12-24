-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
import Rust.GlazeJoinedSign.Funs.Blocks
import Rust.GlazeJoinedSign.Funs.Toss
import Rust.GlazeJoinedSign.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::coordinator::commit_request]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.commit_request
  (pool1 : pool.Public) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  wire.head pool1.sid block

/-- [glaze_joined::coordinator::all_of]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.all_of_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some l =>
    let v ← Slice.index_usize replies l
    let i := alloc.vec.Vec.len v
    ok (cont (iter1, ok1 && (i = len)))

/-- [glaze_joined::coordinator::all_of]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.all_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => coordinator.all_of_loop.body replies len iter1 ok2)
    (iter, ok1)

/-- [glaze_joined::coordinator::all_of]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.all_of
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len replies
  coordinator.all_of_loop { start := 0#usize, «end» := i } replies len true

/-- [glaze_joined::coordinator::add_cells]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.add_cells_loop.body
  (bits : Std.U32) (vals : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (acc : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some x =>
    let i ← Slice.index_usize acc x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) vals
        x
    let i2 ← i + i1
    let i3 ← 1#u32 <<< bits
    let i4 ← i3 - 1#u32
    let i5 ← lift (i2 &&& i4)
    let s ← Slice.update acc x i5
    ok (cont (iter1, s))

/-- [glaze_joined::coordinator::add_cells]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.add_cells_loop
  (iter : core.ops.range.Range Std.Usize) (acc : Slice Std.U32)
  (bits : Std.U32) (vals : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, acc1) => coordinator.add_cells_loop.body bits vals iter1 acc1)
    (iter, acc)

/-- [glaze_joined::coordinator::add_cells]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.add_cells
  (acc : Slice Std.U32) (b : Slice Std.U8) (bits : Std.U32) :
  Result (Bool × (Slice Std.U32))
  := do
  let i := Slice.len acc
  let o ← wire.unpack_bits b bits i
  match o with
  | none => ok (false, acc)
  | some vals =>
    let i1 := Slice.len acc
    let acc1 ←
      coordinator.add_cells_loop { start := 0#usize, «end» := i1 } acc bits
        vals
    ok (true, acc1)

/-- [glaze_joined::coordinator::added]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.added_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (acc : alloc.vec.Vec Std.U32)
  (cms : alloc.vec.Vec (Array Std.U8 64#usize)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (Array Std.U8 64#usize)) × Bool) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (acc, cms, ok1))
  | some l =>
    let v ← Slice.index_usize replies l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 64#usize }
    let v1 ← wire.arrays 64#usize s
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v1 0#usize
    let cms1 ← alloc.vec.Vec.push cms a
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut acc)
    let v2 ← Slice.index_usize replies l
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := 64#usize }
    let (b, s3) ← coordinator.add_cells s1 s2 bits
    let acc1 := deref_mut_back s3
    ok (cont (iter1, acc1, cms1, ok1 && b))

/-- [glaze_joined::coordinator::added]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.added_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32)
  (acc : alloc.vec.Vec Std.U32) (cms : alloc.vec.Vec (Array Std.U8 64#usize))
  (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    Bool)
  := do
  loop
    (fun (iter1, acc1, cms1, ok2) => coordinator.added_loop.body replies bits
      iter1 acc1 cms1 ok2)
    (iter, acc, cms, ok1)

/-- [glaze_joined::coordinator::added]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.added
  (replies : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32) (count : Std.Usize)
  :
  Result (Option ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    Std.U32)))
  := do
  let acc ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  let i := Slice.len replies
  let cms := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len replies
  let (acc1, cms1, ok1) ←
    coordinator.added_loop { start := 0#usize, «end» := i1 } replies bits acc
      cms true
  if ok1
  then ok (some (cms1, acc1))
  else ok none

/-- [glaze_joined::coordinator::cut]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.cut_loop.body
  (sid : Array Std.U8 64#usize) (block : Std.Usize) (acc : Slice Std.U32)
  (per : Std.Usize) (bits : Std.U32) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, leaves))
  | some k =>
    let i ← k * count
    let i1 ← i / per
    let i2 ← k + 1#usize
    let i3 ← i2 * count
    let i4 ← i3 / per
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) acc { start := i1, «end» := i4 }
    let sum ← wire.pack_bits s bits (alloc.vec.Vec.new Std.U8)
    let s1 := alloc.vec.Vec.deref sum
    let a ← wire.sum_leaf sid block k s1
    let leaves1 ← alloc.vec.Vec.push leaves a
    let sums1 ← alloc.vec.Vec.push sums sum
    ok (cont (iter1, sums1, leaves1))

/-- [glaze_joined::coordinator::cut]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.cut_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (block : Std.Usize) (acc : Slice Std.U32) (per : Std.Usize) (bits : Std.U32)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) (count : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  loop
    (fun (iter1, sums1, leaves1) => coordinator.cut_loop.body sid block acc per
      bits count iter1 sums1 leaves1)
    (iter, sums, leaves)

/-- [glaze_joined::coordinator::cut]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.cut
  (sid : Array Std.U8 64#usize) (block : Std.Usize) (acc : Slice Std.U32)
  (per : Std.Usize) (bits : Std.U32) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  let sums := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) per
  let leaves := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) per
  let count := Slice.len acc
  coordinator.cut_loop { start := 0#usize, «end» := per } sid block acc per
    bits sums leaves count

/-- [glaze_joined::coordinator::in_window]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.in_window_loop.body
  (g : keys.Group) (picks : Slice (Option steer.Pick))
  (scores : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let o1 ← Slice.index_usize picks k
    let b := core.option.Option.is_some o1
    if b
    then
      let v ← Slice.index_usize scores k
      let s := alloc.vec.Vec.deref v
      let b1 ← wire.in_window g s
      if b1
      then let out1 ← alloc.vec.Vec.push out k
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [glaze_joined::coordinator::in_window]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.in_window_loop
  (iter : core.ops.range.Range Std.Usize) (g : keys.Group)
  (picks : Slice (Option steer.Pick))
  (scores : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.in_window_loop.body g picks scores iter1
      out1)
    (iter, out)

/-- [glaze_joined::coordinator::in_window]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.in_window
  (g : keys.Group) (picks : Slice (Option steer.Pick))
  (scores : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len scores
  coordinator.in_window_loop { start := 0#usize, «end» := i } g picks scores
    (alloc.vec.Vec.new Std.Usize)

/-- [glaze_joined::coordinator::first_least]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.first_least_loop.body
  (picks : Slice (Option steer.Pick)) (passing : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (best : Option Std.Usize)
  (least : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize) ×
    Std.U64) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some i =>
    let i1 ← Slice.index_usize passing i
    let o1 ← Slice.index_usize picks i1
    match o1 with
    | none => ok (cont (iter1, best, least))
    | some pick =>
      let b := core.option.Option.is_none best
      if b
      then
        let i2 ← Slice.index_usize passing i
        ok (cont (iter1, some i2, pick.score))
      else
        if pick.score < least
        then
          let i2 ← Slice.index_usize passing i
          ok (cont (iter1, some i2, pick.score))
        else ok (cont (iter1, best, least))

/-- [glaze_joined::coordinator::first_least]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.first_least_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice (Option steer.Pick))
  (passing : Slice Std.Usize) (best : Option Std.Usize) (least : Std.U64) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, best1, least1) => coordinator.first_least_loop.body picks
      passing iter1 best1 least1)
    (iter, best, least)

/-- [glaze_joined::coordinator::first_least]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.first_least
  (picks : Slice (Option steer.Pick)) (passing : Slice Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len passing
  coordinator.first_least_loop { start := 0#usize, «end» := i } picks passing
    none core.num.U64.MAX

/-- [glaze_joined::coordinator::add_path]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.add_path_loop.body
  (tree1 : Slice (alloc.vec.Vec (Array Std.U8 64#usize))) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some level =>
    let v ← Slice.index_usize tree1 level
    let i ← k >>> level
    let i1 ← lift (i ^^^ 1#usize)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v i1
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_joined::coordinator::add_path]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.add_path_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (tree1 : Slice (alloc.vec.Vec (Array Std.U8 64#usize))) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_path_loop.body tree1 k iter1 out1)
    (iter, out)

/-- [glaze_joined::coordinator::add_path]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.add_path
  (out : alloc.vec.Vec Std.U8)
  (tree1 : Slice (alloc.vec.Vec (Array Std.U8 64#usize))) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len tree1
  let i1 ← i - 1#usize
  coordinator.add_path_loop { start := 0#usize, «end» := i1 } out tree1 k

/-- [glaze_joined::coordinator::framed]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.framed_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some l =>
    let v ← Slice.index_usize replies l
    let i := alloc.vec.Vec.len v
    let b : Bool ←
      if i >= wire.LINK
      then
        do
        let v1 ← Slice.index_usize replies l
        let i1 := alloc.vec.Vec.len v1
        let i2 ← i1 - wire.LINK
        let i3 ← lift (UScalar.cast .Usize core.num.U16.MAX)
        ok (i2 <= i3)
      else ok false
    ok (cont (iter1, ok1 && b))

/-- [glaze_joined::coordinator::framed]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.framed_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => coordinator.framed_loop.body replies iter1 ok2)
    (iter, ok1)

/-- [glaze_joined::coordinator::framed]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.framed
  (replies : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len replies
  coordinator.framed_loop { start := 0#usize, «end» := i } replies true

/-- [glaze_joined::coordinator::requests]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.requests_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (front : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done front)
  | some l =>
    let v ← Slice.index_usize replies l
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := wire.LINK }
    let front1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front s
    ok (cont (iter1, front1))

/-- [glaze_joined::coordinator::requests]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.requests_loop0
  (iter : core.ops.range.Range Std.Usize) (front : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, front1) => coordinator.requests_loop0.body replies iter1
      front1)
    (iter, front)

/-- [glaze_joined::coordinator::requests]: loop body 2:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.requests_loop1_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done request)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let v ← Slice.index_usize replies i1
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := wire.LINK }
    let i2 := Slice.len rest
    let i3 ← lift (UScalar.cast .U16 i2)
    let a ← lift (core.num.U16.to_le_bytes i3)
    let s ← lift (Array.to_slice a)
    let request1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s
    let request2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request1 rest
    ok (cont (iter1, request2))

/-- [glaze_joined::coordinator::requests]: loop 2:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.requests_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (request : alloc.vec.Vec Std.U8)
  (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => coordinator.requests_loop1_loop0.body replies
      places iter1 request1)
    (iter, request)

/-- [glaze_joined::coordinator::requests]: loop body 1:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.requests_loop1.body
  (front : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (threshold : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some place1 =>
    let request ← alloc.vec.CloneVec.clone core.clone.CloneU8 front
    let places ← blocks.verified place1 t threshold
    let i := alloc.vec.Vec.len places
    let request1 ←
      coordinator.requests_loop1_loop0 { start := 0#usize, «end» := i } replies
        request places
    let out1 ← alloc.vec.Vec.push out request1
    ok (cont (iter1, out1))

/-- [glaze_joined::coordinator::requests]: loop 1:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.requests_loop1
  (iter : core.ops.range.Range Std.Usize) (front : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (threshold : Std.Usize)
  (t : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.requests_loop1.body front replies
      threshold t iter1 out1)
    (iter, out)

/-- [glaze_joined::coordinator::requests]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.requests
  (front : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (threshold : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let t := Slice.len replies
  let front1 ←
    coordinator.requests_loop0 { start := 0#usize, «end» := t } front replies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
  coordinator.requests_loop1 { start := 0#usize, «end» := t } front1 replies
    threshold t out

/-- [glaze_joined::coordinator::add_response]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.add_response_loop.body
  (vals : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.I64) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    Bool) (Bool × (Slice Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, sum))
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) vals
        x
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) vals
        x
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← Slice.index_usize sum x
    let i5 ← i4 + i3
    let s ← Slice.update sum x i5
    ok (cont (iter1, s, ok1 && (i1 < rows.RESPONSE_PRIME)))

/-- [glaze_joined::coordinator::add_response]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.add_response_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.I64)
  (vals : alloc.vec.Vec Std.U32) (ok1 : Bool) :
  Result (Bool × (Slice Std.I64))
  := do
  loop
    (fun (iter1, sum1, ok2) => coordinator.add_response_loop.body vals iter1
      sum1 ok2)
    (iter, sum, ok1)

/-- [glaze_joined::coordinator::add_response]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.add_response
  (sum : Slice Std.I64) (reply : Slice Std.U8) :
  Result (Bool × (Slice Std.I64))
  := do
  let i := Slice.len sum
  let o ← wire.unpack_bits reply wire.RESPONSE_BITS i
  match o with
  | none => ok (false, sum)
  | some vals =>
    let i1 := Slice.len sum
    coordinator.add_response_loop { start := 0#usize, «end» := i1 } sum vals
      true

/-- [glaze_joined::coordinator::moved]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.moved
  (g : keys.Group) (c : Array Std.I64 256#usize) (j : Std.Usize) :
  Result (Array Std.I64 256#usize)
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  match gp.centre with
  | none => ok (Array.repeat 256#usize 0#i64)
  | some u0 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) u0 j
    glaze.ring.mul_sparse c a

/-- [glaze_joined::coordinator::combined]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.combined_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.I64)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × Bool) ((alloc.vec.Vec Std.I64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, ok1))
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let v ← Slice.index_usize replies i
    let s1 := alloc.vec.Vec.deref v
    let (b, s2) ← coordinator.add_response s s1
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1, ok1 && b))

/-- [glaze_joined::coordinator::combined]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.combined_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (sum : alloc.vec.Vec Std.I64)
  (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.I64) × Bool)
  := do
  loop
    (fun (iter1, sum1, ok2) => coordinator.combined_loop0.body replies iter1
      sum1 ok2)
    (iter, sum, ok1)

/-- [glaze_joined::coordinator::combined]: loop body 2:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.combined_loop1_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (sum : alloc.vec.Vec Std.I64)
  (step : Std.U32) (j : Std.Usize) (off : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Array.index_usize off i
    let i2 ← wire.prime.reduce_signed i1
    let i3 ← wire.prime.mul i2 step
    let off1 ← lift (UScalar.hcast .I64 i3)
    let i4 ← j * glaze.ring.N
    let i5 ← i4 + i
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) sum
        i5
    let i7 ← i6 - off1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let i8 ← Array.index_usize a i
    let i9 ← i7 + i8
    let i10 ← wire.prime.reduce_signed i9
    let value ← wire.prime.centre i10
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) z j
    let a2 ← Array.update a1 i value
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [glaze_joined::coordinator::combined]: loop 2:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.combined_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (sum : alloc.vec.Vec Std.I64)
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) (step : Std.U32)
  (j : Std.Usize) (off : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, z1) => coordinator.combined_loop1_loop0.body v sum step j off
      iter1 z1)
    (iter, z)

/-- [glaze_joined::coordinator::combined]: loop body 1:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.combined_loop1.body
  (g : keys.Group) (pick : steer.Pick) (sum : alloc.vec.Vec Std.I64)
  (step : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (steer.Pick × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, z))
  | some j =>
    let off ← coordinator.moved g pick.c j
    let z1 ←
      coordinator.combined_loop1_loop0
        { start := 0#usize, «end» := glaze.ring.N } pick.offset sum z step j
        off
    ok (cont (iter1, z1))

/-- [glaze_joined::coordinator::combined]: loop 1:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.combined_loop1
  (iter : core.ops.range.Range Std.Usize) (g : keys.Group) (pick : steer.Pick)
  (sum : alloc.vec.Vec Std.I64) (z : alloc.vec.Vec (Array Std.I64 256#usize))
  (step : Std.U32) :
  Result (steer.Pick × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, z1) => coordinator.combined_loop1.body g pick sum step iter1
      z1)
    (iter, z)

/-- [glaze_joined::coordinator::combined]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.combined
  (g : keys.Group) (pick : steer.Pick) (replies : Slice (alloc.vec.Vec Std.U8))
  :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let l ← glaze.params.Format.l gp.row.core.format
  let i ← l * glaze.ring.N
  let sum ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let i1 := Slice.len replies
  let (sum1, ok1) ←
    coordinator.combined_loop0 { start := 0#usize, «end» := i1 } replies sum
      true
  if ok1
  then
    let a := Array.repeat 256#usize 0#i64
    let z ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
        a l
    let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let i2 ← grid.bits gp1.row
    let i3 ← 1#i64 <<< i2
    let step ← wire.prime.inverse i3
    let (pick1, z1) ←
      coordinator.combined_loop1 { start := 0#usize, «end» := l } g pick sum1 z
        step
    let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let i4 ← wire.hash_bytes g
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) pick1.c_tilde
        { «end» := i4 }
    let s1 := alloc.vec.Vec.deref z1
    let s2 := alloc.vec.Vec.deref pick1.w1
    glaze.fips.Public.finish gp2.public s s1 s2
  else ok none

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::new]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.new
  (group : keys.Group) (pool1 : pool.Public) (block : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option coordinator.Block)
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let size ← wire.cells_bytes group
  let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let i ← glaze.params.Format.k gp2.row.core.format
  let i1 ← gp.row.core.per_block * i
  let count ← i1 * glaze.ring.N
  let gp3 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let i2 := alloc.vec.Vec.len pool1.set
  if i2 != gp3.row.core.signers
  then ok none
  else
    let i3 := Slice.len replies
    if i3 != gp3.row.core.signers
    then ok none
    else
      let i4 ← gp.row.core.per_block * size
      let i5 ← 64#usize + i4
      let b ← coordinator.all_of replies i5
      if b
      then
        let o ← coordinator.added replies gp1.row.core.cell_bits count
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (cms, acc) := val
          let s := alloc.vec.Vec.deref acc
          let (sums, leaves) ←
            coordinator.cut pool1.sid block s gp.row.core.per_block
              gp1.row.core.cell_bits
          let s1 := alloc.vec.Vec.deref leaves
          let tree1 ← wire.sum_tree s1
          let a := Array.repeat 64#usize 0#u8
          ok (some
            {
              group,
              pool := pool1,
              block,
              cms,
              sums,
              tree := tree1,
              seeds := (alloc.vec.Vec.new Std.U8),
              mu := a,
              picks := (alloc.vec.Vec.new (Option steer.Pick)),
              scores :=
                (alloc.vec.Vec.new (alloc.vec.Vec glaze_proof.field.Fp))
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            coordinator.Block residual
      else ok none

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::reveal_request]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.reveal_request
  (self : coordinator.Block) : Result (alloc.vec.Vec Std.U8) := do
  let out ← wire.head self.pool.sid self.block
  let s := alloc.vec.Vec.deref self.cms
  let i := alloc.vec.Vec.len self.tree
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.U8 64#usize))) self.tree i1
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v 0#usize
  let a1 ← wire.bound s a
  let s1 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_seeds]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.Block.take_seeds_loop.body
  (p : pool.Public) (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (pool.Public × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, seeds))
  | some l =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.set l
    let i2 ← lift (UScalar.cast .U32 i)
    let context ← toss.context p.sid i1 i2
    let v1 ← Slice.index_usize replies l
    let i3 := alloc.vec.Vec.len v1
    if i3 = size
    then
      let s ← lift (Array.to_slice context)
      let v2 ← Slice.index_usize replies l
      let s1 := alloc.vec.Vec.deref v2
      let a ← wire.pad_commit s s1
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v l
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
      if b
      then
        let v3 ← Slice.index_usize replies l
        let s2 := alloc.vec.Vec.deref v3
        let seeds1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 seeds s2
        ok (cont (iter1, seeds1))
      else ok (cont (iter1, seeds))
    else ok (cont (iter1, seeds))

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_seeds]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.Block.take_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (p : pool.Public) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) (size : Std.Usize)
  (seeds : alloc.vec.Vec Std.U8) :
  Result (pool.Public × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, seeds1) => coordinator.Block.take_seeds_loop.body p i v
      replies size iter1 seeds1)
    (iter, seeds)

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_seeds]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.take_seeds
  (self : coordinator.Block) (message : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Bool × coordinator.Block)
  := do
  let size ← wire.seed_bytes self.group
  let i := Slice.len replies
  let i1 ← size * i
  let seeds := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len replies
  let i3 := alloc.vec.Vec.len self.cms
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i3
  let (p, seeds1) ←
    coordinator.Block.take_seeds_loop { start := 0#usize, «end» := i4 }
      self.pool self.block self.cms replies size seeds
  let i5 := alloc.vec.Vec.len seeds1
  let i6 := alloc.vec.Vec.len self.cms
  let i7 ← size * i6
  if i5 != i7
  then ok (false, { self with pool := p })
  else
    let i8 := Slice.len replies
    let i9 := alloc.vec.Vec.len self.cms
    if i8 != i9
    then ok (false, { self with pool := p })
    else
      let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref self.group
      let a ← glaze.fips.mu gp.public message
      ok (true, { self with pool := p, seeds := seeds1, mu := a })

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::steer]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.steer
  (self : coordinator.Block) (k : Std.Usize) : Result (Option steer.Pick) := do
  let s := alloc.vec.Vec.deref self.pool.set
  let s1 := alloc.vec.Vec.deref self.sums
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) s1 k
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 := alloc.vec.Vec.deref val
    let s3 := alloc.vec.Vec.deref self.seeds
    let o1 ← wire.open_sum self.group self.pool.sid s self.block k s2 s3
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref self.group
      let s4 := alloc.vec.Vec.deref val1
      steer.steer gp.steering self.mu s4
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        steer.Pick residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      steer.Pick residual

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::score_request]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.Block.score_request_loop.body
  (picks : alloc.vec.Vec (Option steer.Pick)) (bytes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        steer.Pick)) picks k
    match o1 with
    | none =>
      let a := Array.repeat 64#usize 0#u8
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := bytes }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    | some pick =>
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) pick.c_tilde
          { «end» := bytes }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::score_request]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.Block.score_request_loop
  (iter : core.ops.range.Range Std.Usize)
  (picks : alloc.vec.Vec (Option steer.Pick)) (out : alloc.vec.Vec Std.U8)
  (bytes : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Block.score_request_loop.body picks bytes
      iter1 out1)
    (iter, out)

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::score_request]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.score_request
  (self : coordinator.Block) (picks : alloc.vec.Vec (Option steer.Pick)) :
  Result ((alloc.vec.Vec Std.U8) × coordinator.Block)
  := do
  let out ← wire.head self.pool.sid self.block
  let bytes ← wire.hash_bytes self.group
  let i := alloc.vec.Vec.len picks
  let out1 ←
    coordinator.Block.score_request_loop { start := 0#usize, «end» := i } picks
      out bytes
  ok (out1,
    {
      self
        with
        picks,
        scores := (alloc.vec.Vec.new (alloc.vec.Vec glaze_proof.field.Fp))
    })

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_scores]: loop body 1:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.Block.take_scores_loop0_loop0.body
  (values : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (scores : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scores)
  | some k =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_proof.field.Fp)) scores k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) values k
    let v1 ← alloc.vec.Vec.push v f
    let scores1 := index_mut_back v1
    ok (cont (iter1, scores1))

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_scores]: loop 1:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.Block.take_scores_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (scores : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (values : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, scores1) => coordinator.Block.take_scores_loop0_loop0.body
      values iter1 scores1)
    (iter, scores)

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_scores]: loop body 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.coordinator.Block.take_scores_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (replies : Slice (alloc.vec.Vec Std.U8)) (per : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (scores : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) (Bool × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (true, scores))
  | some l =>
    let v1 ← Slice.index_usize replies l
    let s := alloc.vec.Vec.deref v1
    let o1 ← wire.get_fps s per
    match o1 with
    | none => ok (done (false, v))
    | some values =>
      let scores1 ←
        coordinator.Block.take_scores_loop0_loop0
          { start := 0#usize, «end» := per } scores values
      ok (cont (iter1, scores1))

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_scores]: loop 0:
    Source: 'glaze/joined/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_joined.coordinator.Block.take_scores_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (replies : Slice (alloc.vec.Vec Std.U8)) (per : Std.Usize)
  (scores : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (Bool × (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, scores1) => coordinator.Block.take_scores_loop0.body v replies
      per iter1 scores1)
    (iter, scores)

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::take_scores]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.take_scores
  (self : coordinator.Block) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Bool × coordinator.Block)
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref self.group
  let i := Slice.len replies
  let i1 := alloc.vec.Vec.len self.cms
  if i != i1
  then ok (false, self)
  else
    let i2 := alloc.vec.Vec.len self.picks
    if i2 != gp.row.core.per_block
    then ok (false, self)
    else
      let i3 := Slice.len replies
      let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i3
      let scores ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec
          glaze_proof.field.Fp.Insts.CoreCloneClone) v gp.row.core.per_block
      let i4 := Slice.len replies
      let (b, v1) ←
        coordinator.Block.take_scores_loop0 { start := 0#usize, «end» := i4 }
          self.scores replies gp.row.core.per_block scores
      ok (b, { self with scores := v1 })

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::passing]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.passing
  (self : coordinator.Block) : Result (alloc.vec.Vec Std.Usize) := do
  let s := alloc.vec.Vec.deref self.picks
  let s1 := alloc.vec.Vec.deref self.scores
  coordinator.in_window self.group s s1

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::call]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.call
  (self : coordinator.Block) : Result (Option Std.Usize) := do
  let s := alloc.vec.Vec.deref self.picks
  let v ← coordinator.Block.passing self
  let s1 := alloc.vec.Vec.deref v
  coordinator.first_least s s1

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::prove_request]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.prove_request
  (self : coordinator.Block) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.scores
  if k >= i
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let out ← wire.head self.pool.sid self.block
    let i1 ← lift (UScalar.cast .U16 k)
    let a ← lift (core.num.U16.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.sums k
    let s1 := alloc.vec.Vec.deref v
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let s2 := alloc.vec.Vec.deref self.tree
    let out3 ← coordinator.add_path out2 s2 k
    let s3 := alloc.vec.Vec.deref self.seeds
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) self.scores k
    let s4 := alloc.vec.Vec.deref v1
    let v2 ← wire.put_fps s4
    let s5 := alloc.vec.Vec.deref v2
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s5

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::answer_requests]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.answer_requests
  (self : coordinator.Block) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len replies
  let i1 := alloc.vec.Vec.len self.cms
  if i != i1
  then ok none
  else
    let b ← coordinator.framed replies
    if b
    then
      let v ← wire.head self.pool.sid self.block
      let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref self.group
      let v1 ← coordinator.requests v replies gp.row.core.t
      ok (some v1)
    else ok none

/-- [glaze_joined::coordinator::{glaze_joined::coordinator::Block<'a>}::combine]:
    Source: 'glaze/joined/src/coordinator.rs' -/
def _root_.glaze_joined.coordinator.Block.combine
  (self : coordinator.Block) (k : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s := alloc.vec.Vec.deref self.picks
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
      steer.Pick)) s k
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← core.option.Option.as_ref val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := Slice.len replies
      let i1 := alloc.vec.Vec.len self.cms
      if i != i1
      then ok none
      else coordinator.combined self.group val1 replies
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

end glaze_joined
