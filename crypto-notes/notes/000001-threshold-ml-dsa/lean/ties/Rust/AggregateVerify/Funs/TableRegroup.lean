-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.TableTerms
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Models.Plain
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::table::regroup::terms_of]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.terms_of_loop.body
  (keys : Slice (Array Std.U64 11#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (table.terms.Term 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (table.terms.Term 4#usize))) (alloc.vec.Vec (table.terms.Term 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize keys i
    let i1 ← Array.index_usize k 2#usize
    let i2 ← Array.index_usize k 3#usize
    let i3 ← Array.index_usize k 4#usize
    let i4 ← Array.index_usize k 5#usize
    let i5 ← Array.index_usize k 6#usize
    let i6 ← Array.index_usize k 0#usize
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← Array.index_usize k 1#usize
    let i9 ← lift (UScalar.cast .U32 i8)
    let i10 ← Array.index_usize k 7#usize
    let i11 ← Array.index_usize k 8#usize
    let i12 ← Array.index_usize k 9#usize
    let i13 ← Array.index_usize k 10#usize
    let out1 ←
      alloc.vec.Vec.push out
        ({
           ty := i7,
           tpl := i9,
           run := { r0 := i1, sr := i2, c0 := i3, sc := i4, len := i5 },
           coef := (Array.make 4#usize [ i10, i11, i12, i13 ])
         } : table.terms.Term 4#usize)
    ok (cont (iter1, out1))

/-- [aggregate_verify::table::regroup::terms_of]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.terms_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : Slice (Array Std.U64 11#usize))
  (out : alloc.vec.Vec (table.terms.Term 4#usize)) :
  Result (alloc.vec.Vec (table.terms.Term 4#usize))
  := do
  loop
    (fun (iter1, out1) => table.regroup.terms_of_loop.body keys iter1 out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::terms_of]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.terms_of
  (keys : Slice (Array Std.U64 11#usize)) :
  Result (alloc.vec.Vec (table.terms.Term 4#usize))
  := do
  let i := Slice.len keys
  table.regroup.terms_of_loop { start := 0#usize, «end» := i } keys
    (alloc.vec.Vec.new (table.terms.Term 4#usize))

/-- [aggregate_verify::table::regroup::holds]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.holds
  (m : Array Std.U64 4#usize) (y : Std.Usize) : Result Bool := do
  let i ← y / 64#usize
  let i1 ← Array.index_usize m i
  let i2 ← y % 64#usize
  let i3 ← i1 >>> i2
  let i4 ← lift (i3 &&& 1#u64)
  ok (i4 = 1#u64)

/-- [aggregate_verify::table::regroup::add_terms]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.add_terms_loop.body
  (m : Array Std.U64 4#usize) (r : table.terms.Run)
  (head : Array Std.U64 10#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 11#usize))) (alloc.vec.Vec (Array Std.U64 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let b ← table.regroup.holds m y
    if b
    then
      let i ← lift (UScalar.cast .U64 y)
      let i1 ← Array.index_usize head 0#usize
      let i2 ← Array.index_usize head 1#usize
      let i3 ← Array.index_usize head 2#usize
      let i4 ← Array.index_usize head 3#usize
      let i5 ← Array.index_usize head 4#usize
      let out1 ←
        alloc.vec.Vec.push out
          (Array.make 11#usize [
             i, i1, r.r0, r.sr, r.c0, r.sc, r.len, i2, i3, i4, i5
             ] : Array Std.U64 11#usize)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [aggregate_verify::table::regroup::add_terms]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.add_terms_loop
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U64 4#usize)
  (r : table.terms.Run) (head : Array Std.U64 10#usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 11#usize))
  := do
  loop
    (fun (iter1, out1) => table.regroup.add_terms_loop.body m r head iter1
      out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::add_terms]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.add_terms
  (m : Array Std.U64 4#usize) (n : Std.Usize) (r : table.terms.Run)
  (head : Array Std.U64 10#usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 11#usize))
  := do
  let i ← n * n
  table.regroup.add_terms_loop { start := 0#usize, «end» := i } m r head out

/-- [aggregate_verify::table::regroup::MOST_CELLS]
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.regroup.MOST_CELLS : Result Std.Usize := 1#usize <<< 20#i32

/-- [aggregate_verify::table::regroup::add_runs]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.add_runs_loop.body
  (m : Array Std.U64 4#usize) (n : Std.Usize) (runs : Slice table.terms.Run)
  (head : Array Std.U64 10#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 11#usize))) (Bool × (alloc.vec.Vec (Array Std.U64 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (true, out))
  | some i =>
    let r ← Slice.index_usize runs i
    let out1 ← table.regroup.add_terms m n r head out
    let i1 := alloc.vec.Vec.len out1
    let i2 ← table.regroup.MOST_CELLS
    if i1 > i2
    then ok (done (false, out1))
    else ok (cont (iter1, out1))

/-- [aggregate_verify::table::regroup::add_runs]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.add_runs_loop
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U64 4#usize)
  (n : Std.Usize) (runs : Slice table.terms.Run)
  (head : Array Std.U64 10#usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) :
  Result (Bool × (alloc.vec.Vec (Array Std.U64 11#usize)))
  := do
  loop
    (fun (iter1, out1) => table.regroup.add_runs_loop.body m n runs head iter1
      out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::add_runs]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.add_runs
  (m : Array Std.U64 4#usize) (n : Std.Usize) (runs : Slice table.terms.Run)
  (head : Array Std.U64 10#usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) :
  Result (Bool × (alloc.vec.Vec (Array Std.U64 11#usize)))
  := do
  let i := Slice.len runs
  table.regroup.add_runs_loop { start := 0#usize, «end» := i } m n runs head
    out

/-- [aggregate_verify::table::regroup::pairs_of]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.pairs_of_loop.body
  (shared : Slice (Array Std.U64 6#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize))) (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize shared i
    let i1 ← Array.index_usize a 4#usize
    let a1 ← Slice.index_usize shared i
    let i2 ← Array.index_usize a1 5#usize
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ i1, i2 ] : Array Std.U64
        2#usize)
    ok (cont (iter1, out1))

/-- [aggregate_verify::table::regroup::pairs_of]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.pairs_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (shared : Slice (Array Std.U64 6#usize))
  (out : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, out1) => table.regroup.pairs_of_loop.body shared iter1 out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::pairs_of]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[reducible]
def _root_.aggregate_verify.table.regroup.pairs_of
  (shared : Slice (Array Std.U64 6#usize)) («at» : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  table.regroup.pairs_of_loop { start := «at», «end» } shared
    (alloc.vec.Vec.new (Array Std.U64 2#usize))

/-- [aggregate_verify::table::regroup::same]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.same_loop.body
  {N : Std.Usize} (x : Array Std.U64 N) (y : Array Std.U64 N) (w : Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if i < w
  then
    let i1 ← Array.index_usize x i
    let i2 ← Array.index_usize y i
    if i1 = i2
    then let i3 ← i + 1#usize
         ok (cont i3)
    else ok (done i)
  else ok (done i)

/-- [aggregate_verify::table::regroup::same]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.same_loop
  {N : Std.Usize} (x : Array Std.U64 N) (y : Array Std.U64 N) (w : Std.Usize)
  (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun i1 => table.regroup.same_loop.body x y w i1)
    i

/-- [aggregate_verify::table::regroup::same]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.same
  {N : Std.Usize} (x : Array Std.U64 N) (y : Array Std.U64 N) (w : Std.Usize) :
  Result Bool
  := do
  let i ← table.regroup.same_loop x y w 0#usize
  ok (i = w)

/-- [aggregate_verify::table::regroup::stretch]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.stretch_loop.body
  {N : Std.Usize} (keys : Slice (Array Std.U64 N)) («at» : Std.Usize)
  (w : Std.Usize) («end» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len keys
  if «end» < i
  then
    let a ← Slice.index_usize keys «at»
    let a1 ← Slice.index_usize keys «end»
    let b ← table.regroup.same a a1 w
    if b
    then let end1 ← «end» + 1#usize
         ok (cont end1)
    else ok (done «end»)
  else ok (done «end»)

/-- [aggregate_verify::table::regroup::stretch]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.stretch_loop
  {N : Std.Usize} (keys : Slice (Array Std.U64 N)) («at» : Std.Usize)
  (w : Std.Usize) («end» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun end1 => table.regroup.stretch_loop.body keys «at» w end1)
    «end»

/-- [aggregate_verify::table::regroup::stretch]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.stretch
  {N : Std.Usize} (keys : Slice (Array Std.U64 N)) («at» : Std.Usize)
  (w : Std.Usize) :
  Result Std.Usize
  := do
  let «end» ← «at» + 1#usize
  table.regroup.stretch_loop keys «at» w «end»

/-- [aggregate_verify::table::regroup::find]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.find_loop.body
  (pairs : Slice (Array Std.U64 2#usize)) (r : Std.U64) (c : Std.U64)
  (low : Std.Usize) (high : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if low < high
  then
    let i ← high - low
    let i1 ← i / 2#usize
    let mid ← low + i1
    let a ← Slice.index_usize pairs mid
    let x ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize pairs mid
    let y ← Array.index_usize a1 1#usize
    if x = r
    then
      if y = c
      then ok (done mid)
      else
        if x < r
        then let low1 ← mid + 1#usize
             ok (cont (low1, high))
        else
          if x = r
          then
            if y < c
            then let low1 ← mid + 1#usize
                 ok (cont (low1, high))
            else ok (cont (low, mid))
          else ok (cont (low, mid))
    else
      if x < r
      then let low1 ← mid + 1#usize
           ok (cont (low1, high))
      else
        if x = r
        then
          if y < c
          then let low1 ← mid + 1#usize
               ok (cont (low1, high))
          else ok (cont (low, mid))
        else ok (cont (low, mid))
  else let mid := Slice.len pairs
       ok (done mid)

/-- [aggregate_verify::table::regroup::find]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.find_loop
  (pairs : Slice (Array Std.U64 2#usize)) (r : Std.U64) (c : Std.U64)
  (low : Std.Usize) (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => table.regroup.find_loop.body pairs r c low1 high1)
    (low, high)

/-- [aggregate_verify::table::regroup::find]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.find
  (pairs : Slice (Array Std.U64 2#usize)) (r : Std.U64) (c : Std.U64) :
  Result Std.Usize
  := do
  let high := Slice.len pairs
  table.regroup.find_loop pairs r c 0#usize high

/-- [aggregate_verify::table::regroup::open]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.open
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (r : Std.U64)
  (c : Std.U64) :
  Result Std.Usize
  := do
  let x ← table.regroup.find pairs r c
  let i := Slice.len pairs
  if x < i
  then
    let b ← Slice.index_usize left x
    if b
    then ok x
    else ok (Slice.len pairs)
  else ok (Slice.len pairs)

/-- [aggregate_verify::table::regroup::reach]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.reach_loop.body
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (sr : Std.U64)
  (sc : Std.U64) (len : Std.Usize) (r : Std.U64) (c : Std.U64) :
  Result (ControlFlow (Std.Usize × Std.U64 × Std.U64) Std.Usize)
  := do
  let i := Slice.len pairs
  if len < i
  then
    let i1 ← r + sr
    let i2 ← c + sc
    let i3 ← table.regroup.open pairs left i1 i2
    let i4 := Slice.len pairs
    if i3 < i4
    then
      let len1 ← len + 1#usize
      let r1 ← r + sr
      let c1 ← c + sc
      ok (cont (len1, r1, c1))
    else ok (done len)
  else ok (done len)

/-- [aggregate_verify::table::regroup::reach]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.reach_loop
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (sr : Std.U64)
  (sc : Std.U64) (len : Std.Usize) (r : Std.U64) (c : Std.U64) :
  Result Std.Usize
  := do
  loop
    (fun (len1, r1, c1) => table.regroup.reach_loop.body pairs left sr sc len1
      r1 c1)
    (len, r, c)

/-- [aggregate_verify::table::regroup::reach]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.reach
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (i : Std.Usize)
  (sr : Std.U64) (sc : Std.U64) :
  Result Std.Usize
  := do
  let i1 ← lift (sr ||| sc)
  if i1 = 0#u64
  then ok 1#usize
  else
    let a ← Slice.index_usize pairs i
    let r ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize pairs i
    let c ← Array.index_usize a1 1#usize
    table.regroup.reach_loop pairs left sr sc 1#usize r c

/-- [aggregate_verify::table::regroup::right]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.right
  (pairs : Slice (Array Std.U64 2#usize)) (i : Std.Usize) :
  Result Std.U64
  := do
  let i1 ← i + 1#usize
  let i2 := Slice.len pairs
  if i1 >= i2
  then ok 0#u64
  else
    let x ← Slice.index_usize pairs i
    let i3 ← i + 1#usize
    let y ← Slice.index_usize pairs i3
    let i4 ← Array.index_usize x 0#usize
    let i5 ← Array.index_usize y 0#usize
    if i4 = i5
    then
      let i6 ← Array.index_usize x 1#usize
      let i7 ← Array.index_usize y 1#usize
      if i6 < i7
      then
        let i8 ← Array.index_usize y 1#usize
        let i9 ← Array.index_usize x 1#usize
        i8 - i9
      else ok 0#u64
    else ok 0#u64

/-- [aggregate_verify::table::regroup::longest]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.longest_loop.body
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (i : Std.Usize)
  (ways : Array (Array Std.U64 2#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (i1 : Std.Usize) (i2 : Std.U64)
  (i3 : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U64 ×
    Std.U64) (Std.Usize × Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i1, i2, i3))
  | some w =>
    let a ← Array.index_usize ways w
    let sr ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize ways w
    let sc ← Array.index_usize a1 1#usize
    let len ← table.regroup.reach pairs left i sr sc
    if len > 1#usize
    then
      if len >= i1
      then ok (cont (iter1, len, sr, sc))
      else ok (cont (iter1, i1, i2, i3))
    else ok (cont (iter1, i1, i2, i3))

/-- [aggregate_verify::table::regroup::longest]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.longest_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (i : Std.Usize)
  (ways : Array (Array Std.U64 2#usize) 4#usize) (i1 : Std.Usize)
  (i2 : Std.U64) (i3 : Std.U64) :
  Result (Std.Usize × Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, i4, i5, i6) => table.regroup.longest_loop.body pairs left i
      ways iter1 i4 i5 i6)
    (iter, i1, i2, i3)

/-- [aggregate_verify::table::regroup::longest]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.longest
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (i : Std.Usize)
  (down : Std.U64) :
  Result (Std.Usize × Std.U64 × Std.U64)
  := do
  let a := Array.repeat 2#usize 2#u64
  let i1 ← table.regroup.right pairs i
  let a1 := Array.repeat 2#usize 1#u64
  table.regroup.longest_loop { start := 0#usize, «end» := 4#usize } pairs left
    i
    (Array.make 4#usize [
      a, Array.make 2#usize [ 0#u64, i1 ], Array.make 2#usize [ down, 0#u64 ],
      a1
      ]) 1#usize 0#u64 0#u64

/-- [aggregate_verify::table::regroup::take]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.take_loop.body
  (pairs : Slice (Array Std.U64 2#usize)) (sr : Std.U64) (sc : Std.U64)
  (most : Std.Usize) (left : Slice Bool) (len : Std.Usize) (r : Std.U64)
  (c : Std.U64) :
  Result (ControlFlow ((Slice Bool) × Std.Usize × Std.U64 × Std.U64) ((Slice
    Bool) × Std.Usize))
  := do
  if len < most
  then
    let i ← r + sr
    let i1 ← c + sc
    let x ← table.regroup.open pairs left i i1
    let i2 := Slice.len pairs
    if x = i2
    then ok (done (left, len))
    else
      let s ← Slice.update left x false
      let len1 ← len + 1#usize
      let r1 ← r + sr
      let c1 ← c + sc
      ok (cont (s, len1, r1, c1))
  else ok (done (left, len))

/-- [aggregate_verify::table::regroup::take]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.take_loop
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (sr : Std.U64)
  (sc : Std.U64) (most : Std.Usize) (len : Std.Usize) (r : Std.U64)
  (c : Std.U64) :
  Result ((Slice Bool) × Std.Usize)
  := do
  loop
    (fun (left1, len1, r1, c1) => table.regroup.take_loop.body pairs sr sc most
      left1 len1 r1 c1)
    (left, len, r, c)

/-- [aggregate_verify::table::regroup::take]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.take
  (pairs : Slice (Array Std.U64 2#usize)) (left : Slice Bool) (i : Std.Usize)
  (sr : Std.U64) (sc : Std.U64) (most : Std.Usize) :
  Result (table.terms.Run × (Slice Bool))
  := do
  let a ← Slice.index_usize pairs i
  let r0 ← Array.index_usize a 0#usize
  let a1 ← Slice.index_usize pairs i
  let c0 ← Array.index_usize a1 1#usize
  let s ← Slice.update left i false
  let (left1, len) ← table.regroup.take_loop pairs s sr sc most 1#usize r0 c0
  let i1 ← lift (UScalar.cast .U64 len)
  ok ({ r0, sr, c0, sc, len := i1 }, left1)

/-- [aggregate_verify::table::regroup::downs]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.downs_loop0.body
  (pairs : Slice (Array Std.U64 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (by_column : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 3#usize))) (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done by_column)
  | some i =>
    let a ← Slice.index_usize pairs i
    let i1 ← Array.index_usize a 1#usize
    let a1 ← Slice.index_usize pairs i
    let i2 ← Array.index_usize a1 0#usize
    let i3 ← lift (UScalar.cast .U64 i)
    let by_column1 ←
      alloc.vec.Vec.push by_column (Array.make 3#usize [ i1, i2, i3 ] : Array
        Std.U64 3#usize)
    ok (cont (iter1, by_column1))

/-- [aggregate_verify::table::regroup::downs]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.downs_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U64 2#usize))
  (by_column : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 3#usize))
  := do
  loop
    (fun (iter1, by_column1) => table.regroup.downs_loop0.body pairs iter1
      by_column1)
    (iter, by_column)

/-- [aggregate_verify::table::regroup::downs]: loop body 1:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.downs_loop1.body
  (by_column : alloc.vec.Vec (Array Std.U64 3#usize))
  (iter : core.ops.range.Range Std.Usize) (down : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done down)
  | some k =>
    let i ← k - 1#usize
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        3#usize)) by_column i
    let y ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        3#usize)) by_column k
    let i1 ← Array.index_usize x 0#usize
    let i2 ← Array.index_usize y 0#usize
    if i1 = i2
    then
      let i3 ← Array.index_usize x 1#usize
      let i4 ← Array.index_usize y 1#usize
      if i3 < i4
      then
        let i5 ← Array.index_usize y 1#usize
        let i6 ← Array.index_usize x 1#usize
        let step ← i5 - i6
        let i7 ← Array.index_usize x 2#usize
        let i8 ← lift (UScalar.cast .Usize i7)
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U64) down i8
        let down1 := index_mut_back step
        ok (cont (iter1, down1))
      else ok (cont (iter1, down))
    else ok (cont (iter1, down))

/-- [aggregate_verify::table::regroup::downs]: loop 1:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.downs_loop1
  (iter : core.ops.range.Range Std.Usize)
  (by_column : alloc.vec.Vec (Array Std.U64 3#usize))
  (down : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, down1) => table.regroup.downs_loop1.body by_column iter1
      down1)
    (iter, down)

/-- [aggregate_verify::table::regroup::downs]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.downs
  (pairs : Slice (Array Std.U64 2#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len pairs
  let by_column ←
    table.regroup.downs_loop0 { start := 0#usize, «end» := i } pairs
      (alloc.vec.Vec.new (Array Std.U64 3#usize))
  let by_column1 ← table.terms.sort_keys by_column
  let i1 := Slice.len pairs
  let down ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := alloc.vec.Vec.len by_column1
  table.regroup.downs_loop1 { start := 1#usize, «end» := i2 } by_column1 down

/-- [aggregate_verify::table::regroup::cover]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.cover_loop.body
  (pairs : Slice (Array Std.U64 2#usize)) (down : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec table.terms.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec table.terms.Run)) (alloc.vec.Vec table.terms.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) left i
    if b
    then
      let s := alloc.vec.Vec.deref left
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
          down i
      let (len, sr, sc) ← table.regroup.longest pairs s i i1
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut left)
      let (r, s2) ← table.regroup.take pairs s1 i sr sc len
      let out1 ← alloc.vec.Vec.push out r
      let left1 := deref_mut_back s2
      ok (cont (iter1, left1, out1))
    else ok (cont (iter1, left, out))

/-- [aggregate_verify::table::regroup::cover]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.cover_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Array Std.U64 2#usize)) (down : alloc.vec.Vec Std.U64)
  (left : alloc.vec.Vec Bool) (out : alloc.vec.Vec table.terms.Run) :
  Result (alloc.vec.Vec table.terms.Run)
  := do
  loop
    (fun (iter1, left1, out1) => table.regroup.cover_loop.body pairs down iter1
      left1 out1)
    (iter, left, out)

/-- [aggregate_verify::table::regroup::cover]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.cover
  (pairs : Slice (Array Std.U64 2#usize)) :
  Result (alloc.vec.Vec table.terms.Run)
  := do
  let down ← table.regroup.downs pairs
  let i := Slice.len pairs
  let left ← alloc.vec.from_elem core.clone.CloneBool true i
  let i1 := Slice.len pairs
  table.regroup.cover_loop { start := 0#usize, «end» := i1 } pairs down left
    (alloc.vec.Vec.new table.terms.Run)

/-- [aggregate_verify::table::regroup::add_shared]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.add_shared_loop.body
  (shared : Slice (Array Std.U64 6#usize)) (n : Std.Usize)
  (head : Array Std.U64 10#usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U64 11#usize)) × Std.Usize)
    (Bool × (alloc.vec.Vec (Array Std.U64 11#usize))))
  := do
  let i := Slice.len shared
  if «at» < i
  then
    let «end» ← table.regroup.stretch shared «at» 4#usize
    let a ← Slice.index_usize shared «at»
    let i1 ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize shared «at»
    let i2 ← Array.index_usize a1 1#usize
    let a2 ← Slice.index_usize shared «at»
    let i3 ← Array.index_usize a2 2#usize
    let a3 ← Slice.index_usize shared «at»
    let i4 ← Array.index_usize a3 3#usize
    let v ← table.regroup.pairs_of shared «at» «end»
    let s := alloc.vec.Vec.deref v
    let v1 ← table.regroup.cover s
    let s1 := alloc.vec.Vec.deref v1
    let (b, out1) ←
      table.regroup.add_runs (Array.make 4#usize [ i1, i2, i3, i4 ]) n s1 head
        out
    if b
    then ok (cont (out1, «end»))
    else ok (done (false, out1))
  else ok (done (true, out))

/-- [aggregate_verify::table::regroup::add_shared]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.add_shared_loop
  (shared : Slice (Array Std.U64 6#usize)) (n : Std.Usize)
  (head : Array Std.U64 10#usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) («at» : Std.Usize) :
  Result (Bool × (alloc.vec.Vec (Array Std.U64 11#usize)))
  := do
  loop
    (fun (out1, at1) => table.regroup.add_shared_loop.body shared n head out1
      at1)
    (out, «at»)

/-- [aggregate_verify::table::regroup::add_shared]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[reducible]
def _root_.aggregate_verify.table.regroup.add_shared
  (shared : Slice (Array Std.U64 6#usize)) (n : Std.Usize)
  (head : Array Std.U64 10#usize)
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) :
  Result (Bool × (alloc.vec.Vec (Array Std.U64 11#usize)))
  := do
  table.regroup.add_shared_loop shared n head out 0#usize

/-- [aggregate_verify::table::regroup::plus]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.plus
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize a 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize a 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 ^^^ i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [aggregate_verify::table::regroup::flip]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.flip
  (m : Array Std.U64 4#usize) (y : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← y % 64#usize
  let i1 ← 1#u64 <<< i
  let i2 ← y / 64#usize
  let i3 ← Array.index_usize m i2
  let i4 ← lift (i3 ^^^ i1)
  Array.update m i2 i4

/-- [aggregate_verify::table::regroup::BLOCK]
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.table.regroup.BLOCK : Std.U64 := 256#u64

/-- [aggregate_verify::table::regroup::mask]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.mask_loop.body
  (cells : Slice (Array Std.U64 3#usize)) (diagonal : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let a ← Slice.index_usize cells i
    let i1 ← Array.index_usize a 2#usize
    if i1 >= table.regroup.BLOCK
    then let m1 ← table.regroup.plus m diagonal
         ok (cont (iter1, m1))
    else
      let a1 ← Slice.index_usize cells i
      let i2 ← Array.index_usize a1 2#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let m1 ← table.regroup.flip m i3
      ok (cont (iter1, m1))

/-- [aggregate_verify::table::regroup::mask]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.mask_loop
  (iter : core.ops.range.Range Std.Usize)
  (cells : Slice (Array Std.U64 3#usize)) (diagonal : Array Std.U64 4#usize)
  (m : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, m1) => table.regroup.mask_loop.body cells diagonal iter1 m1)
    (iter, m)

/-- [aggregate_verify::table::regroup::mask]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.mask
  (cells : Slice (Array Std.U64 3#usize)) («at» : Std.Usize)
  («end» : Std.Usize) (diagonal : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let m := Array.repeat 4#usize 0#u64
  table.regroup.mask_loop { start := «at», «end» } cells diagonal m

/-- [aggregate_verify::table::regroup::line]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.line_loop.body
  («from» : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let i1 ← step * i
    let i2 ← «from» + i1
    let m1 ← table.regroup.flip m i2
    ok (cont (iter1, m1))

/-- [aggregate_verify::table::regroup::line]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.line_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Std.Usize)
  (step : Std.Usize) (m : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, m1) => table.regroup.line_loop.body «from» step iter1 m1)
    (iter, m)

/-- [aggregate_verify::table::regroup::line]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.line
  (n : Std.Usize) («from» : Std.Usize) (step : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  let m := Array.repeat 4#usize 0#u64
  table.regroup.line_loop { start := 0#usize, «end» := n } «from» step m

/-- [aggregate_verify::table::regroup::keyed]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.keyed
  (p : Array Std.U64 4#usize) (r : Std.U64) (c : Std.U64) :
  Result (Array Std.U64 6#usize)
  := do
  let i ← Array.index_usize p 0#usize
  let i1 ← Array.index_usize p 1#usize
  let i2 ← Array.index_usize p 2#usize
  let i3 ← Array.index_usize p 3#usize
  ok (Array.make 6#usize [ i, i1, i2, i3, r, c ])

/-- [aggregate_verify::table::regroup::within]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.within
  (m : Array Std.U64 4#usize) (p : Array Std.U64 4#usize) : Result Bool := do
  let i ← Array.index_usize m 0#usize
  let i1 ← Array.index_usize p 0#usize
  let i2 ← lift (i &&& i1)
  let i3 ← Array.index_usize p 0#usize
  if i2 = i3
  then
    let i4 ← Array.index_usize m 1#usize
    let i5 ← Array.index_usize p 1#usize
    let i6 ← lift (i4 &&& i5)
    let i7 ← Array.index_usize p 1#usize
    if i6 = i7
    then
      let i8 ← Array.index_usize m 2#usize
      let i9 ← Array.index_usize p 2#usize
      let i10 ← lift (i8 &&& i9)
      let i11 ← Array.index_usize p 2#usize
      if i10 = i11
      then
        let i12 ← Array.index_usize m 3#usize
        let i13 ← Array.index_usize p 3#usize
        let i14 ← lift (i12 &&& i13)
        let i15 ← Array.index_usize p 3#usize
        ok (i14 = i15)
      else ok false
    else ok false
  else ok false

/-- [aggregate_verify::table::regroup::parts]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.parts_loop0.body
  (shapes : Slice (Array Std.U64 4#usize)) (r : Std.U64) (c : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U64 4#usize)
  (out : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × (alloc.vec.Vec (Array Std.U64 6#usize))) ((Array Std.U64
    4#usize) × (alloc.vec.Vec (Array Std.U64 6#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, out))
  | some s =>
    let a ← Slice.index_usize shapes s
    let b ← table.regroup.within m a
    if b
    then
      let a1 ← Slice.index_usize shapes s
      let m1 ← table.regroup.plus m a1
      let a2 ← Slice.index_usize shapes s
      let a3 ← table.regroup.keyed a2 r c
      let out1 ← alloc.vec.Vec.push out a3
      ok (cont (iter1, m1, out1))
    else ok (cont (iter1, m, out))

/-- [aggregate_verify::table::regroup::parts]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.parts_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U64 4#usize)
  (shapes : Slice (Array Std.U64 4#usize)) (r : Std.U64) (c : Std.U64)
  (out : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result ((Array Std.U64 4#usize) × (alloc.vec.Vec (Array Std.U64 6#usize)))
  := do
  loop
    (fun (iter1, m1, out1) => table.regroup.parts_loop0.body shapes r c iter1
      m1 out1)
    (iter, m, out)

/-- [aggregate_verify::table::regroup::parts]: loop body 1:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.parts_loop1.body
  (m : Array Std.U64 4#usize) (r : Std.U64) (c : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 6#usize))) (alloc.vec.Vec (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let b ← table.regroup.holds m y
    if b
    then
      let a ← table.regroup.line 1#usize y 0#usize
      let a1 ← table.regroup.keyed a r c
      let out1 ← alloc.vec.Vec.push out a1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [aggregate_verify::table::regroup::parts]: loop 1:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.parts_loop1
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.U64 4#usize)
  (r : Std.U64) (c : Std.U64) (out : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, out1) => table.regroup.parts_loop1.body m r c iter1 out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::parts]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.parts
  (m : Array Std.U64 4#usize) (n : Std.Usize)
  (shapes : Slice (Array Std.U64 4#usize)) (r : Std.U64) (c : Std.U64)
  (out : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  let i := Slice.len shapes
  let (m1, out1) ←
    table.regroup.parts_loop0 { start := 0#usize, «end» := i } m shapes r c out
  let i1 ← n * n
  table.regroup.parts_loop1 { start := 0#usize, «end» := i1 } m1 r c out1

/-- [aggregate_verify::table::regroup::shared]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.shared_loop.body
  (cells : Slice (Array Std.U64 3#usize)) (n : Std.Usize)
  (shapes : Slice (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array Std.U64 6#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U64 6#usize)) × Std.Usize)
    (alloc.vec.Vec (Array Std.U64 6#usize)))
  := do
  let i := Slice.len cells
  if «at» < i
  then
    let «end» ← table.regroup.stretch cells «at» 2#usize
    let a ← Slice.index_usize shapes 0#usize
    let a1 ← table.regroup.mask cells «at» «end» a
    let a2 ← Slice.index_usize cells «at»
    let i1 ← Array.index_usize a2 0#usize
    let a3 ← Slice.index_usize cells «at»
    let i2 ← Array.index_usize a3 1#usize
    let out1 ← table.regroup.parts a1 n shapes i1 i2 out
    ok (cont (out1, «end»))
  else ok (done out)

/-- [aggregate_verify::table::regroup::shared]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.shared_loop
  (cells : Slice (Array Std.U64 3#usize)) (n : Std.Usize)
  (shapes : Slice (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array Std.U64 6#usize)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  loop
    (fun (out1, at1) => table.regroup.shared_loop.body cells n shapes out1 at1)
    (out, «at»)

/-- [aggregate_verify::table::regroup::shared]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.shared
  (cells : Slice (Array Std.U64 3#usize)) (n : Std.Usize)
  (shapes : Slice (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  let out ←
    table.regroup.shared_loop cells n shapes (alloc.vec.Vec.new (Array Std.U64
      6#usize)) 0#usize
  table.terms.sort_keys out

/-- [aggregate_verify::table::regroup::add_cells]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.add_cells_loop.body
  (r : table.terms.Run) (b : Std.U32) (low : Std.U64)
  (iter : core.ops.range.Range Std.U64) (block : Bool)
  (out : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Bool × (alloc.vec.Vec
    (Array Std.U64 3#usize))) (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done out)
  | some i =>
    if block
    then
      let i1 ← r.r0 >>> b
      let i2 ← i1 + i
      let i3 ← r.c0 >>> b
      let i4 ← i3 + i
      let out1 ←
        alloc.vec.Vec.push out
          (Array.make 3#usize [ i2, i4, table.regroup.BLOCK ] : Array Std.U64
          3#usize)
      ok (cont (iter1, true, out1))
    else
      let i1 ← r.sr * i
      let x ← r.r0 + i1
      let i2 ← r.sc * i
      let y ← r.c0 + i2
      let i3 ← x >>> b
      let i4 ← y >>> b
      let i5 ← lift (x &&& low)
      let i6 ← lift (y &&& low)
      let i7 ← i6 <<< b
      let i8 ← i5 + i7
      let out1 ←
        alloc.vec.Vec.push out (Array.make 3#usize [ i3, i4, i8 ] : Array
          Std.U64 3#usize)
      ok (cont (iter1, false, out1))

/-- [aggregate_verify::table::regroup::add_cells]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.add_cells_loop
  (iter : core.ops.range.Range Std.U64) (r : table.terms.Run) (b : Std.U32)
  (block : Bool) (out : alloc.vec.Vec (Array Std.U64 3#usize)) (low : Std.U64)
  :
  Result (alloc.vec.Vec (Array Std.U64 3#usize))
  := do
  loop
    (fun (iter1, block1, out1) => table.regroup.add_cells_loop.body r b low
      iter1 block1 out1)
    (iter, block, out)

/-- [aggregate_verify::table::regroup::add_cells]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.add_cells
  (r : table.terms.Run) (b : Std.U32) (block : Bool) (count : Std.U64)
  (out : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 3#usize))
  := do
  let i ← 1#u64 <<< b
  let low ← i - 1#u64
  table.regroup.add_cells_loop { start := 0#u64, «end» := count } r b block out
    low

/-- [aggregate_verify::table::regroup::whole]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.whole (r : table.terms.Run) (b : Std.U32) : Result Bool := do
  let i ← 1#u64 <<< b
  let low ← i - 1#u64
  if r.sr = 1#u64
  then
    if r.sc = 1#u64
    then
      let i1 ← lift (r.r0 &&& low)
      if i1 = 0#u64
      then
        let i2 ← lift (r.c0 &&& low)
        if i2 = 0#u64
        then let i3 ← lift (r.len &&& low)
             ok (i3 = 0#u64)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [aggregate_verify::table::regroup::cells]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.cells_loop.body
  (order : Slice (Array Std.U64 10#usize)) (b : Std.U32) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 3#usize))) (Option (alloc.vec.Vec (Array Std.U64 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => let out1 ← table.terms.sort_keys out
            ok (done (some out1))
  | some i =>
    let k ← Slice.index_usize order i
    let i1 ← Array.index_usize k 5#usize
    let i2 ← Array.index_usize k 6#usize
    let i3 ← Array.index_usize k 7#usize
    let i4 ← Array.index_usize k 8#usize
    let count ← Array.index_usize k 9#usize
    let block ←
      table.regroup.whole
        { r0 := i1, sr := i2, c0 := i3, sc := i4, len := count } b
    let count1 ← if block
                 then count >>> b
                 else ok count
    let i5 := alloc.vec.Vec.len out
    let i6 ← room - i5
    let i7 ← lift (UScalar.cast .U64 i6)
    if count1 > i7
    then ok (done none)
    else
      let out1 ←
        table.regroup.add_cells
          { r0 := i1, sr := i2, c0 := i3, sc := i4, len := count } b block
          count1 out
      ok (cont (iter1, out1))

/-- [aggregate_verify::table::regroup::cells]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.cells_loop
  (iter : core.ops.range.Range Std.Usize)
  (order : Slice (Array Std.U64 10#usize)) (b : Std.U32) (room : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (Option (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  loop
    (fun (iter1, out1) => table.regroup.cells_loop.body order b room iter1
      out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::cells]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[reducible]
def _root_.aggregate_verify.table.regroup.cells
  (order : Slice (Array Std.U64 10#usize)) («at» : Std.Usize)
  («end» : Std.Usize) (b : Std.U32) (room : Std.Usize) :
  Result (Option (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  table.regroup.cells_loop { start := «at», «end» } order b room
    (alloc.vec.Vec.new (Array Std.U64 3#usize))

/-- [aggregate_verify::table::regroup::by_template]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.by_template_loop.body
  (v : alloc.vec.Vec (table.terms.Term 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 10#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 10#usize))) (alloc.vec.Vec (Array Std.U64 10#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term 4#usize)) v i
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term 4#usize)) v i
    let e := t1.coef
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term 4#usize)) v i
    let i1 ← lift (core.convert.num.FromU64U32.from t2.tpl)
    let i2 ← Array.index_usize e 0#usize
    let i3 ← Array.index_usize e 1#usize
    let i4 ← Array.index_usize e 2#usize
    let i5 ← Array.index_usize e 3#usize
    let out1 ←
      alloc.vec.Vec.push out
        (Array.make 10#usize [
           i1, i2, i3, i4, i5, t.run.r0, t.run.sr, t.run.c0, t.run.sc,
           t.run.len
           ] : Array Std.U64 10#usize)
    ok (cont (iter1, out1))

/-- [aggregate_verify::table::regroup::by_template]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.by_template_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (table.terms.Term 4#usize))
  (out : alloc.vec.Vec (Array Std.U64 10#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 10#usize))
  := do
  loop
    (fun (iter1, out1) => table.regroup.by_template_loop.body v iter1 out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::by_template]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.by_template
  (t : table.terms.Terms 4#usize) :
  Result (alloc.vec.Vec (Array Std.U64 10#usize))
  := do
  let i := alloc.vec.Vec.len t.terms
  let out ←
    table.regroup.by_template_loop { start := 0#usize, «end» := i } t.terms
      (alloc.vec.Vec.new (Array Std.U64 10#usize))
  table.terms.sort_keys out

/-- [aggregate_verify::table::regroup::shapes]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.shapes_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← table.regroup.line n j n
    let out1 ← alloc.vec.Vec.push out a
    let i ← n * j
    let a1 ← table.regroup.line n i 1#usize
    let out2 ← alloc.vec.Vec.push out1 a1
    ok (cont (iter1, out2))

/-- [aggregate_verify::table::regroup::shapes]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.shapes_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, out1) => table.regroup.shapes_loop.body n iter1 out1)
    (iter, out)

/-- [aggregate_verify::table::regroup::shapes]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.shapes
  (n : Std.Usize) : Result (alloc.vec.Vec (Array Std.U64 4#usize)) := do
  let i ← n + 1#usize
  let a ← table.regroup.line n 0#usize i
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.U64 4#usize)) a
  table.regroup.shapes_loop { start := 0#usize, «end» := n } n out

/-- [aggregate_verify::table::regroup::regrouped_keys]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.regrouped_keys_loop.body
  (b : Std.U32) (n : Std.Usize)
  (order : alloc.vec.Vec (Array Std.U64 10#usize))
  (shapes : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) («at» : Std.Usize)
  (room : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U64 11#usize)) × Std.Usize ×
    Std.Usize) (Option (alloc.vec.Vec (Array Std.U64 11#usize))))
  := do
  let i := alloc.vec.Vec.len order
  if «at» < i
  then
    let s := alloc.vec.Vec.deref order
    let «end» ← table.regroup.stretch s «at» 5#usize
    let s1 := alloc.vec.Vec.deref order
    let o ← table.regroup.cells s1 «at» «end» b room
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let s3 := alloc.vec.Vec.deref shapes
      let v ← table.regroup.shared s2 n s3
      let s4 := alloc.vec.Vec.deref v
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U64 10#usize)) order «at»
      let (b1, out1) ← table.regroup.add_shared s4 n a out
      if b1
      then
        let i1 := alloc.vec.Vec.len val
        let room1 ← room - i1
        ok (cont (out1, «end», room1))
      else ok (done none)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o1 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec (Array Std.U64 11#usize)) residual
      ok (done o1)
  else ok (done (some out))

/-- [aggregate_verify::table::regroup::regrouped_keys]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.regrouped_keys_loop
  (b : Std.U32) (n : Std.Usize)
  (order : alloc.vec.Vec (Array Std.U64 10#usize))
  (shapes : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array Std.U64 11#usize)) («at» : Std.Usize)
  (room : Std.Usize) :
  Result (Option (alloc.vec.Vec (Array Std.U64 11#usize)))
  := do
  loop
    (fun (out1, at1, room1) => table.regroup.regrouped_keys_loop.body b n order
      shapes out1 at1 room1)
    (out, «at», room)

/-- [aggregate_verify::table::regroup::regrouped_keys]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.regrouped_keys
  (t : table.terms.Terms 4#usize) (b : Std.U32) :
  Result (Option (alloc.vec.Vec (Array Std.U64 11#usize)))
  := do
  let n ← 1#usize <<< b
  let order ← table.regroup.by_template t
  let shapes ← table.regroup.shapes n
  let room ← table.regroup.MOST_CELLS
  table.regroup.regrouped_keys_loop b n order shapes (alloc.vec.Vec.new (Array
    Std.U64 11#usize)) 0#usize room

/-- [aggregate_verify::table::regroup::RB]
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.table.regroup.RB : Std.Usize := 5#usize

/-- [aggregate_verify::table::regroup::regrouped]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.regrouped
  (t : table.terms.Terms 4#usize) (b : Std.U32) :
  Result (Option (table.terms.Terms 4#usize))
  := do
  let o ← table.regroup.regrouped_keys t b
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let val1 ← table.terms.sort_keys val
    let mu ← t.mu_max - b
    let m ← t.m_max - b
    let i ← lift (UScalar.cast .U32 table.regroup.RB)
    let i1 ← 2#u32 * b
    let i2 ← 1#usize <<< i1
    let types ←
      alloc.vec.from_elem table.terms.TypeDims.Insts.CoreCloneClone
        { mu, m, rb := i } i2
    let i3 ← 2#u32 * b
    let v ←
      alloc.vec.CloneVec.clone (table.terms.Template.Insts.CoreCloneClone
        4#usize) t.templates
    let s := alloc.vec.Vec.deref val1
    let v1 ← table.regroup.terms_of s
    let r ←
      table.terms.Terms.check_form
        {
          mu_max := mu,
          m_max := m,
          lty := i3,
          types,
          templates := v,
          terms := v1
        }
    match r with
    | core.result.Result.Ok _ =>
      ok (some
        {
          mu_max := mu,
          m_max := m,
          lty := i3,
          types,
          templates := v,
          terms := v1
        })
    | core.result.Result.Err _ => ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (table.terms.Terms 4#usize) residual

/-- [aggregate_verify::table::regroup::blocks]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.blocks_loop.body
  (v : alloc.vec.Vec (table.terms.Term 4#usize)) (b : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (points : Bool) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    if points
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (table.terms.Term 4#usize)) v i
      if t.run.len = 1#u64
      then let count1 ← count + 1#usize
           ok (cont (iter1, true, count1))
      else
        let t1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (table.terms.Term 4#usize)) v i
        let b1 ← table.regroup.whole t1.run b
        if b1
        then let count1 ← count + 1#usize
             ok (cont (iter1, true, count1))
        else ok (cont (iter1, true, count))
    else
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (table.terms.Term 4#usize)) v i
      let b1 ← table.regroup.whole t.run b
      if b1
      then let count1 ← count + 1#usize
           ok (cont (iter1, false, count1))
      else ok (cont (iter1, false, count))

/-- [aggregate_verify::table::regroup::blocks]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.blocks_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (table.terms.Term 4#usize)) (b : Std.U32) (points : Bool)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, points1, count1) => table.regroup.blocks_loop.body v b iter1
      points1 count1)
    (iter, points, count)

/-- [aggregate_verify::table::regroup::blocks]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.blocks
  (t : table.terms.Terms 4#usize) (b : Std.U32) (points : Bool) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len t.terms
  table.regroup.blocks_loop { start := 0#usize, «end» := i } t.terms b points
    0#usize

/-- [aggregate_verify::table::regroup::MOST]
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.table.regroup.MOST : Std.U32 := 4#u32

/-- [aggregate_verify::table::regroup::CB]
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.table.regroup.CB : Std.Usize := 6#usize

/-- [aggregate_verify::table::regroup::bits]: loop body 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.regroup.bits_loop.body
  (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize)) (along : Std.Usize)
  (b : Std.U32) :
  Result (ControlFlow Std.U32 Std.U32)
  := do
  if b > 0#u32
  then
    let i3 ← lift (UScalar.cast .U32 table.regroup.CB)
    let i4 ← i3 + b
    let i5 ← i4 + 3#u32
    if i >= i5
    then
      let i6 ← lift (UScalar.cast .U32 table.regroup.RB)
      let i7 ← i6 + b
      let i8 ← i7 + 3#u32
      if i1 >= i8
      then
        let i9 ←
          table.regroup.blocks
            {
              mu_max := i,
              m_max := i1,
              lty := i2,
              types := v,
              templates := v1,
              terms := v2
            } b false
        let i10 ← along / 2#usize
        if i9 > i10
        then ok (done b)
        else let b1 ← b - 1#u32
             ok (cont b1)
      else let b1 ← b - 1#u32
           ok (cont b1)
    else let b1 ← b - 1#u32
         ok (cont b1)
  else ok (done b)

/-- [aggregate_verify::table::regroup::bits]: loop 0:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.regroup.bits_loop
  (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize)) (along : Std.Usize)
  (b : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun b1 => table.regroup.bits_loop.body i i1 i2 v v1 v2 along b1)
    b

/-- [aggregate_verify::table::regroup::bits]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.bits (t : table.terms.Terms 4#usize) : Result Std.U32 := do
  let i := alloc.vec.Vec.len t.types
  if i = 0#usize
  then ok 0#u32
  else
    let td ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        table.terms.TypeDims) t.types 0#usize
    let i1 ← lift (UScalar.cast .U32 table.regroup.RB)
    if td.rb != i1
    then ok 0#u32
    else
      let along ← table.regroup.blocks t 0#u32 true
      table.regroup.bits_loop t.mu_max t.m_max t.lty t.types t.templates
        t.terms along table.regroup.MOST

/-- [aggregate_verify::table::regroup::point]:
    Source: 'aggregate/verify/src/table/regroup.rs' -/
def _root_.aggregate_verify.table.regroup.point
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (t : table.terms.Terms 4#usize) (b : Std.U32) (p : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let b1 ← lift (UScalar.cast .Usize b)
  let i ← lift (UScalar.cast .Usize t.mu_max)
  let (col, rest) ← core.slice.Slice.split_at p i
  let i1 ← lift (UScalar.cast .Usize t.m_max)
  let (row, rest1) ← core.slice.Slice.split_at rest i1
  let i2 ← table.regroup.RB + b1
  let low_row ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      row { start := table.regroup.RB, «end» := i2 }
  let i3 ← table.regroup.CB + b1
  let low_col ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      col { start := table.regroup.CB, «end» := i3 }
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) col { «end» := table.regroup.CB }
  let out ← alloc.slice.Slice.to_vec coremarkerCopyInst.cloneInst s
  let i4 ← table.regroup.CB + b1
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice T) col { start := i4 }
  let out1 ←
    alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out s1
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) row { «end» := table.regroup.RB }
  let out2 ←
    alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out1 s2
  let i5 ← table.regroup.RB + b1
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice T) row { start := i5 }
  let out3 ←
    alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out2 s3
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) rest1 { «end» := 2#usize }
  let out4 ←
    alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out3 s4
  let out5 ←
    alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out4 low_row
  alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out5 low_col

end aggregate_verify
