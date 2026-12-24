-- Written by code/translate.sh from the crate aggregate-registry. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Registry.Types
import Rust.Registry.Ext
import Rust.Registry.Funs.Code
import Rust.Registry.Funs.Hash
import Rust.Registry.Funs.Rows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_registry

variable [X : Ext]

/-- [aggregate_registry::tree::columns]:
    Source: 'aggregate/registry/src/tree.rs' -/
def _root_.aggregate_registry.tree.columns
  (rows1 : rows.Rows) (log_size : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i ← 64#usize <<< log_size
  let blocks ← i / code.POINTS
  let first ← code.coset 8380417#u64 code.G0 k
  let second ← code.coset 8257537#u64 code.G1 k
  let s := alloc.vec.Vec.deref rows1.first
  let out ←
    code.push_columns 8380417#u64 (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
      first s rows.MATRIX_ROWS blocks
  let out1 ← code.push_powers 8380417#u64 out first log_size
  let s1 := alloc.vec.Vec.deref rows1.keys
  let out2 ← code.push_columns 8380417#u64 out1 first s1 rows.KEY_ROWS blocks
  let s2 := alloc.vec.Vec.deref rows1.second
  let out3 ←
    code.push_columns 8257537#u64 out2 second s2 rows.MATRIX_ROWS blocks
  code.push_powers 8257537#u64 out3 second log_size

/-- [aggregate_registry::tree::leaf]: loop body 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.tree.leaf_loop.body
  (columns : Slice (alloc.vec.Vec Std.U32)) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some w =>
    let i ← 2#usize * w
    let v ← Slice.index_usize columns i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v y
    let i2 ← lift (core.convert.num.FromU64U32.from i1)
    let i3 ← 2#usize * w
    let i4 ← i3 + 1#usize
    let v1 ← Slice.index_usize columns i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 y
    let i6 ← lift (core.convert.num.FromU64U32.from i5)
    let i7 ← i6 <<< 32#i32
    let i8 ← i2 + i7
    let words1 ← alloc.vec.Vec.push words i8
    ok (cont (iter1, words1))

/-- [aggregate_registry::tree::leaf]: loop 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_registry.tree.leaf_loop
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (alloc.vec.Vec Std.U32)) (y : Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => tree.leaf_loop.body columns y iter1 words1)
    (iter, words)

/-- [aggregate_registry::tree::leaf]:
    Source: 'aggregate/registry/src/tree.rs' -/
def _root_.aggregate_registry.tree.leaf
  (columns : Slice (alloc.vec.Vec Std.U32)) (y : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len columns
  let i1 ← i / 2#usize
  let words := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := Slice.len columns
  let i3 ← i2 / 2#usize
  tree.leaf_loop { start := 0#usize, «end» := i3 } columns y words

/-- [aggregate_registry::tree::leaves]: loop body 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.tree.leaves_loop.body
  (columns : Slice (alloc.vec.Vec Std.U32)) (domain : Std.U64)
  (salt : Array Std.U64 7#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 7#usize))) (alloc.vec.Vec (Array Std.U64 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let v ← tree.leaf columns y
    let s := alloc.vec.Vec.deref v
    let a ← hash.hash s domain 1#u64 salt
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [aggregate_registry::tree::leaves]: loop 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_registry.tree.leaves_loop
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (alloc.vec.Vec Std.U32)) (domain : Std.U64)
  (salt : Array Std.U64 7#usize) (out : alloc.vec.Vec (Array Std.U64 7#usize))
  :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  loop
    (fun (iter1, out1) => tree.leaves_loop.body columns domain salt iter1 out1)
    (iter, out)

/-- [aggregate_registry::tree::leaves]:
    Source: 'aggregate/registry/src/tree.rs' -/
def _root_.aggregate_registry.tree.leaves
  (columns : Slice (alloc.vec.Vec Std.U32)) (domain : Std.U64)
  (salt : Array Std.U64 7#usize) :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 7#usize) code.POINTS
  tree.leaves_loop { start := 0#usize, «end» := code.POINTS } columns domain
    salt out

/-- [aggregate_registry::tree::joined]: loop body 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.tree.joined_loop.body
  (digests : Slice (Array Std.U64 7#usize))
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let a ← Slice.index_usize digests i
    let s ← lift (Array.to_slice a)
    let words1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words s
    ok (cont (iter1, words1))

/-- [aggregate_registry::tree::joined]: loop 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_registry.tree.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (digests : Slice (Array Std.U64 7#usize)) (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => tree.joined_loop.body digests iter1 words1)
    (iter, words)

/-- [aggregate_registry::tree::joined]:
    Source: 'aggregate/registry/src/tree.rs' -/
def _root_.aggregate_registry.tree.joined
  (digests : Slice (Array Std.U64 7#usize)) («from» : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← 7#usize * count
  let words := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 ← «from» + count
  tree.joined_loop { start := «from», «end» := i1 } digests words

/-- [aggregate_registry::tree::above]: loop body 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.tree.above_loop.body
  (below : Slice (Array Std.U64 7#usize)) (arity : Std.Usize)
  (domain : Std.U64) (salt : Array Std.U64 7#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 7#usize))) (alloc.vec.Vec (Array Std.U64 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← arity * i
    let v ← tree.joined below i1 arity
    let s := alloc.vec.Vec.deref v
    let a ← hash.hash s domain 1#u64 salt
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [aggregate_registry::tree::above]: loop 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_registry.tree.above_loop
  (iter : core.ops.range.Range Std.Usize)
  (below : Slice (Array Std.U64 7#usize)) (arity : Std.Usize)
  (domain : Std.U64) (salt : Array Std.U64 7#usize)
  (out : alloc.vec.Vec (Array Std.U64 7#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  loop
    (fun (iter1, out1) => tree.above_loop.body below arity domain salt iter1
      out1)
    (iter, out)

/-- [aggregate_registry::tree::above]:
    Source: 'aggregate/registry/src/tree.rs' -/
def _root_.aggregate_registry.tree.above
  (below : Slice (Array Std.U64 7#usize)) (arity : Std.Usize)
  (domain : Std.U64) (salt : Array Std.U64 7#usize) :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  let i := Slice.len below
  let i1 ← i / arity
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 7#usize) i1
  let i2 := Slice.len below
  let i3 ← i2 / arity
  tree.above_loop { start := 0#usize, «end» := i3 } below arity domain salt out

/-- [aggregate_registry::tree::above_by_fours]: loop body 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.tree.above_by_fours_loop.body
  (domain : Std.U64) (salt : Array Std.U64 7#usize)
  (iter : core.ops.range.Range Std.Usize)
  (level : alloc.vec.Vec (Array Std.U64 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 7#usize))) (alloc.vec.Vec (Array Std.U64 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done level)
  | some _ =>
    let s := alloc.vec.Vec.deref level
    let level1 ← tree.above s 4#usize domain salt
    ok (cont (iter1, level1))

/-- [aggregate_registry::tree::above_by_fours]: loop 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_registry.tree.above_by_fours_loop
  (iter : core.ops.range.Range Std.Usize)
  (level : alloc.vec.Vec (Array Std.U64 7#usize)) (domain : Std.U64)
  (salt : Array Std.U64 7#usize) :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  loop
    (fun (iter1, level1) => tree.above_by_fours_loop.body domain salt iter1
      level1)
    (iter, level)

/-- [aggregate_registry::tree::above_by_fours]:
    Source: 'aggregate/registry/src/tree.rs' -/
@[reducible]
def _root_.aggregate_registry.tree.above_by_fours
  (level : alloc.vec.Vec (Array Std.U64 7#usize)) (steps : Std.Usize)
  (domain : Std.U64) (salt : Array Std.U64 7#usize) :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  tree.above_by_fours_loop { start := 0#usize, «end» := steps } level domain
    salt

/-- [aggregate_registry::tree::place]: loop body 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.tree.place_loop.body
  (nodes : Slice (Array Std.U64 7#usize)) (run : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (level : Slice (Array Std.U64 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    7#usize))) (Slice (Array Std.U64 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done level)
  | some s =>
    let a ← Slice.index_usize nodes s
    let i ← s / run
    let i1 ← i * 512#usize
    let i2 ← i1 + k
    let i3 ← i2 * run
    let i4 ← s % run
    let i5 ← i3 + i4
    let s1 ← Slice.update level i5 a
    ok (cont (iter1, s1))

/-- [aggregate_registry::tree::place]: loop 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_registry.tree.place_loop
  (iter : core.ops.range.Range Std.Usize)
  (level : Slice (Array Std.U64 7#usize))
  (nodes : Slice (Array Std.U64 7#usize)) (run : Std.Usize) (k : Std.Usize) :
  Result (Slice (Array Std.U64 7#usize))
  := do
  loop
    (fun (iter1, level1) => tree.place_loop.body nodes run k iter1 level1)
    (iter, level)

/-- [aggregate_registry::tree::place]:
    Source: 'aggregate/registry/src/tree.rs' -/
@[reducible]
def _root_.aggregate_registry.tree.place
  (level : Slice (Array Std.U64 7#usize))
  (nodes : Slice (Array Std.U64 7#usize)) (run : Std.Usize) (k : Std.Usize) :
  Result (Slice (Array Std.U64 7#usize))
  := do
  tree.place_loop { start := 0#usize, «end» := 128#usize } level nodes run k

/-- [aggregate_registry::tree::commitment]: loop body 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.tree.commitment_loop.body
  (log_size : Std.Usize) (cap_log : Std.Usize) (salt : Array Std.U64 7#usize)
  (rows1 : rows.Rows) (domain : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (level : alloc.vec.Vec (Array Std.U64 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 7#usize))) (alloc.vec.Vec (Array Std.U64 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done level)
  | some k =>
    let v ← tree.columns rows1 log_size k
    let s := alloc.vec.Vec.deref v
    let v1 ← tree.leaves s domain salt
    let i ← domain + 1#u64
    let nodes ← tree.above_by_fours v1 3#usize i salt
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut level)
    let s2 := alloc.vec.Vec.deref nodes
    let i1 ← 128#usize >>> cap_log
    let s3 ← tree.place s1 s2 i1 k
    let level1 := deref_mut_back s3
    ok (cont (iter1, level1))

/-- [aggregate_registry::tree::commitment]: loop 0:
    Source: 'aggregate/registry/src/tree.rs' -/
@[rust_loop]
def _root_.aggregate_registry.tree.commitment_loop
  (iter : core.ops.range.Range Std.Usize) (log_size : Std.Usize)
  (cap_log : Std.Usize) (salt : Array Std.U64 7#usize) (rows1 : rows.Rows)
  (domain : Std.U64) (level : alloc.vec.Vec (Array Std.U64 7#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 7#usize))
  := do
  loop
    (fun (iter1, level1) => tree.commitment_loop.body log_size cap_log salt
      rows1 domain iter1 level1)
    (iter, level)

/-- [aggregate_registry::tree::commitment]:
    Source: 'aggregate/registry/src/tree.rs' -/
def _root_.aggregate_registry.tree.commitment
  (log_size : Std.Usize) (cap_log : Std.Usize) (salt : Array Std.U64 7#usize)
  (keys : Slice (Array Std.U8 1952#usize)) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Std.Usize)
  := do
  let known : Bool ←
    if log_size = 8#usize
    then
      if cap_log = 4#usize
      then ok true
      else
        if log_size = 10#usize
        then ok (cap_log = 5#usize)
        else if log_size = 12#usize
             then ok (cap_log = 5#usize)
             else ok false
    else
      if log_size = 10#usize
      then ok (cap_log = 5#usize)
      else if log_size = 12#usize
           then ok (cap_log = 5#usize)
           else ok false
  if known
  then
    let i := Slice.len keys
    let i1 ← 1#usize <<< log_size
    if i > i1
    then let i2 := Slice.len keys
         ok (core.result.Result.Err i2)
    else
      let i2 ← 1#usize <<< log_size
      let r ← rows.rows keys i2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i3 ← lift (UScalar.cast .U64 log_size)
        let i4 ← i3 <<< 8#i32
        let i5 ← 10#u64 + i4
        let i6 ← 6#u64 <<< 14#i32
        let i7 ← i5 + i6
        let i8 ← 3#u64 <<< 18#i32
        let domain ← i7 + i8
        let a := Array.repeat 7#usize 0#u64
        let i9 ← 1#usize <<< 16#i32
        let level ←
          alloc.vec.from_elem (core.clone.CloneArray 7#usize
            core.clone.CloneU64) a i9
        let level1 ←
          tree.commitment_loop { start := 0#usize, «end» := 512#usize }
            log_size cap_log salt val domain level
        let i10 ← 16#usize - cap_log
        let i11 ← i10 / 2#usize
        let i12 ← domain + 1#u64
        let level2 ← tree.above_by_fours level1 i11 i12 salt
        let i13 ← cap_log % 2#usize
        let level3 ←
          if i13 = 1#usize
          then
            do
            let s := alloc.vec.Vec.deref level2
            let i14 ← domain + 1#u64
            tree.above s 2#usize i14 salt
          else ok level2
        let i14 := Slice.len keys
        let i15 ← lift (UScalar.cast .U64 i14)
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ i15 ] : Array Std.U64
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let s := alloc.vec.Vec.deref level3
        let i16 := alloc.vec.Vec.len level3
        let v ← tree.joined s 0#usize i16
        let s1 := alloc.vec.Vec.deref v
        let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret s1
        ok (core.result.Result.Ok ret1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame Std.Usize) residual
  else let i := Slice.len keys
       ok (core.result.Result.Err i)

end aggregate_registry
