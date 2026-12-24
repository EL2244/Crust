-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.OraclePlainKeyed
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::tree::most_siblings]: loop body 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.tree.most_siblings_loop.body
  (depth : Std.Usize) (queries : Std.Usize) (count : Std.Usize)
  (height : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if height < depth
  then
    let i ← depth - height
    let wide ← 1#usize <<< i
    let wide1 ← if wide < queries
                then ok wide
                else ok queries
    let count1 ← count + wide1
    let height1 ← height + 1#usize
    ok (cont (count1, height1))
  else ok (done count)

/-- [aggregate_flat_verify_registered::tree::most_siblings]: loop 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.tree.most_siblings_loop
  (depth : Std.Usize) (queries : Std.Usize) (count : Std.Usize)
  (height : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (count1, height1) => tree.most_siblings_loop.body depth queries count1
      height1)
    (count, height)

/-- [aggregate_flat_verify_registered::tree::most_siblings]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.most_siblings
  (depth : Std.Usize) (queries : Std.Usize) : Result Std.Usize := do
  let count ← tree.most_siblings_loop depth queries 2#usize 1#usize
  count - queries

/-- [aggregate_flat_verify_registered::tree::has_sibling]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.has_sibling («at» : Slice Std.U32) (i : Std.Usize) : Result Bool := do
  let i1 ← Slice.index_usize «at» i
  let i2 ← lift (i1 &&& 1#u32)
  if i2 = 0#u32
  then
    let i3 ← i + 1#usize
    let i4 := Slice.len «at»
    if i3 < i4
    then
      let i5 ← i + 1#usize
      let i6 ← Slice.index_usize «at» i5
      let i7 ← Slice.index_usize «at» i
      let i8 ← i7 + 1#u32
      ok (i6 = i8)
    else ok false
  else ok false

/-- [aggregate_flat_verify_registered::tree::parents]: loop body 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.tree.parents_loop.body
  («at» : Slice Std.U32) (above : alloc.vec.Vec Std.U32) (alone : Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × Std.Usize × Std.Usize)
    ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let i1 := Slice.len «at»
  if i < i1
  then
    let both ← tree.has_sibling «at» i
    let i2 ← Slice.index_usize «at» i
    let i3 ← i2 >>> 1#i32
    let above1 ← alloc.vec.Vec.push above i3
    let i4 ← lift (UScalar.cast_fromBool .Usize (¬ both))
    let alone1 ← alone + i4
    let i5 ← lift (UScalar.cast_fromBool .Usize both)
    let i6 ← 1#usize + i5
    let i7 ← i + i6
    ok (cont (above1, alone1, i7))
  else ok (done (above, alone))

/-- [aggregate_flat_verify_registered::tree::parents]: loop 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.tree.parents_loop
  («at» : Slice Std.U32) (above : alloc.vec.Vec Std.U32) (alone : Std.Usize)
  (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.Usize)
  := do
  loop
    (fun (above1, alone1, i1) => tree.parents_loop.body «at» above1 alone1 i1)
    (above, alone, i)

/-- [aggregate_flat_verify_registered::tree::parents]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.parents
  («at» : Slice Std.U32) : Result ((alloc.vec.Vec Std.U32) × Std.Usize) := do
  let i := Slice.len «at»
  let above := alloc.vec.Vec.with_capacity Std.U32 i
  tree.parents_loop «at» above 0#usize 0#usize

/-- [aggregate_flat_verify_registered::tree::siblings]: loop body 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.tree.siblings_loop.body
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.U32)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some _ =>
    let s := alloc.vec.Vec.deref «at»
    let (above, alone) ← tree.parents s
    let count1 ← count + alone
    ok (cont (iter1, above, count1))

/-- [aggregate_flat_verify_registered::tree::siblings]: loop 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.tree.siblings_loop
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.U32)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1, count1) => tree.siblings_loop.body iter1 at1 count1)
    (iter, «at», count)

/-- [aggregate_flat_verify_registered::tree::siblings]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.siblings
  (depth : Std.Usize) (positions : Slice Std.U32) : Result Std.Usize := do
  let «at» ← alloc.slice.Slice.to_vec core.clone.CloneU32 positions
  tree.siblings_loop { start := 0#usize, «end» := depth } «at» 0#usize

/-- [aggregate_flat_verify_registered::tree::{aggregate_flat_verify_registered::tree::Sent<'a>}::hint]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.Sent.hint
  (self : tree.Sent) : Result ((Option (Slice Std.U64)) × tree.Sent) := do
  let o ← core.slice.Slice.split_at_checked self.rest transcript.whole.DIGEST
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (w, rest) := p
    ok (some w, { rest })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Slice Std.U64) residual
    ok (o1, self)

/-- [aggregate_flat_verify_registered::tree::{aggregate_flat_verify_registered::tree::Sent<'a>}::paired]: loop body 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.tree.Sent.paired_loop.body
  («at» : Slice Std.U32) (known : Slice (Array Std.U64 4#usize))
  (s : Slice Std.U64) (above : alloc.vec.Vec Std.U32)
  (pairs : alloc.vec.Vec Std.U64) (i : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U64) × Std.Usize) ((Option ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U64))) × tree.Sent))
  := do
  let i1 := Slice.len «at»
  if i < i1
  then
    let both ← tree.has_sibling «at» i
    if both
    then
      let i2 ← i + 1#usize
      let a ← Slice.index_usize known i2
      let other ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a ()
      let i3 ← Slice.index_usize «at» i
      let i4 ← i3 >>> 1#i32
      let above1 ← alloc.vec.Vec.push above i4
      let i5 ← Slice.index_usize «at» i
      let i6 ← lift (i5 &&& 1#u32)
      let pairs1 ←
        if i6 = 0#u32
        then
          do
          let a1 ← Slice.index_usize known i
          let s1 ← lift (Array.to_slice a1)
          let pairs2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs s1
          alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 other
        else
          do
          let pairs2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs other
          let a1 ← Slice.index_usize known i
          let s1 ← lift (Array.to_slice a1)
          alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 s1
      let i7 ← lift (UScalar.cast_fromBool .Usize true)
      let i8 ← 1#usize + i7
      let i9 ← i + i8
      ok (cont (s, above1, pairs1, i9))
    else
      let (o, self) ← tree.Sent.hint { rest := s }
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i2 ← Slice.index_usize «at» i
        let i3 ← i2 >>> 1#i32
        let above1 ← alloc.vec.Vec.push above i3
        let i4 ← Slice.index_usize «at» i
        let i5 ← lift (i4 &&& 1#u32)
        let pairs1 ←
          if i5 = 0#u32
          then
            do
            let a ← Slice.index_usize known i
            let s1 ← lift (Array.to_slice a)
            let pairs2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs s1
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 val
          else
            do
            let pairs2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs val
            let a ← Slice.index_usize known i
            let s1 ← lift (Array.to_slice a)
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 s1
        let i6 ← lift (UScalar.cast_fromBool .Usize false)
        let i7 ← 1#usize + i6
        let i8 ← i + i7
        ok (cont (self.rest, above1, pairs1, i8))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U64)) residual
        ok (done (o1, self))
  else ok (done (some (above, pairs), { rest := s }))

/-- [aggregate_flat_verify_registered::tree::{aggregate_flat_verify_registered::tree::Sent<'a>}::paired]: loop 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.tree.Sent.paired_loop
  (s : Slice Std.U64) («at» : Slice Std.U32)
  (known : Slice (Array Std.U64 4#usize)) (above : alloc.vec.Vec Std.U32)
  (pairs : alloc.vec.Vec Std.U64) (i : Std.Usize) :
  Result ((Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U64))) ×
    tree.Sent)
  := do
  loop
    (fun (s1, above1, pairs1, i1) => tree.Sent.paired_loop.body «at» known s1
      above1 pairs1 i1)
    (s, above, pairs, i)

/-- [aggregate_flat_verify_registered::tree::{aggregate_flat_verify_registered::tree::Sent<'a>}::paired]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.Sent.paired
  (self : tree.Sent) («at» : Slice Std.U32)
  (known : Slice (Array Std.U64 4#usize)) :
  Result ((Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U64))) ×
    tree.Sent)
  := do
  let i := Slice.len «at»
  let above := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← 2#usize * transcript.whole.DIGEST
  let i2 := Slice.len «at»
  let i3 ← i1 * i2
  let pairs := alloc.vec.Vec.with_capacity Std.U64 i3
  tree.Sent.paired_loop self.rest «at» known above pairs 0#usize

/-- [aggregate_flat_verify_registered::tree::{aggregate_flat_verify_registered::tree::Sent<'a>}::climb]: loop body 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.tree.Sent.climb_loop.body
  (start : oracle.plain.keyed.Start) (tree1 : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sent)
  («at» : alloc.vec.Vec Std.U32)
  (known : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sent ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U64 4#usize))) ((Option
    (Array Std.U64 4#usize)) × tree.Sent))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := alloc.vec.Vec.len «at»
    if i = 1#usize
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          «at» 0#usize
      if i1 = 0#u32
      then
        let b ← core.slice.Slice.is_empty self.rest
        if b
        then
          let a ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U64 4#usize)) known 0#usize
          ok (done (some a, self))
        else ok (done (none, self))
      else ok (done (none, self))
    else ok (done (none, self))
  | some height =>
    let s := alloc.vec.Vec.deref «at»
    let s1 := alloc.vec.Vec.deref known
    let (o1, self1) ← tree.Sent.paired self s s1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (above, pairs) := val
      let i ← lift (UScalar.cast .U8 height)
      let s2 := alloc.vec.Vec.deref above
      let s3 := alloc.vec.Vec.deref pairs
      let i1 ← 2#usize * transcript.whole.DIGEST
      let known1 ← oracle.plain.keyed.tree_calls start tree1 i s2 s3 i1
      ok (cont (iter1, self1, above, known1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (Array Std.U64 4#usize) residual
      ok (done (o2, self1))

/-- [aggregate_flat_verify_registered::tree::{aggregate_flat_verify_registered::tree::Sent<'a>}::climb]: loop 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.tree.Sent.climb_loop
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sent)
  (start : oracle.plain.keyed.Start) (tree1 : Std.U8)
  («at» : alloc.vec.Vec Std.U32)
  (known : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result ((Option (Array Std.U64 4#usize)) × tree.Sent)
  := do
  loop
    (fun (iter1, self1, at1, known1) => tree.Sent.climb_loop.body start tree1
      iter1 self1 at1 known1)
    (iter, self, «at», known)

/-- [aggregate_flat_verify_registered::tree::{aggregate_flat_verify_registered::tree::Sent<'a>}::climb]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.Sent.climb
  (self : tree.Sent) (start : oracle.plain.keyed.Start)
  (p : (Std.U8 × Std.Usize))
  (rows : ((Slice Std.U32) × (alloc.vec.Vec (Array Std.U64 4#usize)))) :
  Result ((Option (Array Std.U64 4#usize)) × tree.Sent)
  := do
  let (s, known) := rows
  let (tree1, depth) := p
  let «at» ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let i ← depth + 1#usize
  tree.Sent.climb_loop { start := 1#usize, «end» := i } self start tree1 «at»
    known

/-- [aggregate_flat_verify_registered::tree::rising]: loop body 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.tree.rising_loop.body
  (positions : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Slice.index_usize positions i1
    let i3 ← Slice.index_usize positions i
    ok (cont (iter1, ok1 && (i2 < i3)))

/-- [aggregate_flat_verify_registered::tree::rising]: loop 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.tree.rising_loop
  (iter : core.ops.range.Range Std.Usize) (positions : Slice Std.U32)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => tree.rising_loop.body positions iter1 ok2)
    (iter, ok1)

/-- [aggregate_flat_verify_registered::tree::rising]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.rising (positions : Slice Std.U32) : Result Bool := do
  let i := Slice.len positions
  tree.rising_loop { start := 1#usize, «end» := i } positions true

/-- [aggregate_flat_verify_registered::tree::root]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.root
  (start : oracle.plain.keyed.Start) (tree1 : Std.U8) (depth : Std.Usize)
  (positions : Slice Std.U32) (rows : Slice Std.U64) (width : Std.Usize)
  (siblings : Slice Std.U64) :
  Result (Option (Array Std.U64 4#usize))
  := do
  let b ← tree.rising positions
  if b
  then
    let i := Slice.len rows
    let i1 := Slice.len positions
    let i2 ← i1 * width
    if i != i2
    then ok none
    else
      let known ←
        oracle.plain.keyed.tree_calls start tree1 0#u8 positions rows width
      let (o, _) ←
        tree.Sent.climb { rest := siblings } start (tree1, depth) (positions,
          known)
      ok o
  else ok none

/-- [aggregate_flat_verify_registered::tree::numbered]: loop body 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.tree.numbered_loop.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 ← first + i
    let i2 ← lift (UScalar.cast .U32 i1)
    let at1 ← alloc.vec.Vec.push «at» i2
    ok (cont (iter1, at1))

/-- [aggregate_flat_verify_registered::tree::numbered]: loop 0:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.tree.numbered_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  («at» : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, at1) => tree.numbered_loop.body first iter1 at1)
    (iter, «at»)

/-- [aggregate_flat_verify_registered::tree::numbered]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.numbered
  (first : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let «at» := alloc.vec.Vec.with_capacity Std.U32 count
  tree.numbered_loop { start := 0#usize, «end» := count } first «at»

/-- [aggregate_flat_verify_registered::tree::parents_of]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.parents_of
  (start : oracle.plain.keyed.Start) (tree1 : Std.U8) (height : Std.Usize)
  (first : Std.Usize) (below : Slice (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let i := Slice.len below
  let i1 ← i / 2#usize
  let «at» ← tree.numbered first i1
  let i2 ← lift (UScalar.cast .U8 height)
  let s := alloc.vec.Vec.deref «at»
  let s1 ← core.slice.SliceArray.as_flattened below
  let i3 ← 2#usize * transcript.whole.DIGEST
  oracle.plain.keyed.tree_calls start tree1 i2 s s1 i3

/-- [aggregate_flat_verify_registered::tree::leaves_from]:
    Source: 'aggregate/flat-verify/src/tree.rs' -/
def _root_.aggregate_flat_verify_registered.tree.leaves_from
  (start : oracle.plain.keyed.Start) (tree1 : Std.U8) (first : Std.Usize)
  (words1 : Slice Std.U64) (width : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let i := Slice.len words1
  let i1 ← i / width
  let v ← tree.numbered first i1
  let s := alloc.vec.Vec.deref v
  oracle.plain.keyed.tree_calls start tree1 0#u8 s words1 width

end aggregate_flat_verify_registered
