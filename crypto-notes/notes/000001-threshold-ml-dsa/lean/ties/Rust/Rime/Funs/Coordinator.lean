-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Gate
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Session
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Steer
import Rust.Rime.Funs.Wanted
import Rust.Rime.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::coordinator::unsigned_poly]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.unsigned_poly_loop.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← fips.freeze i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [rime::coordinator::unsigned_poly]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.unsigned_poly_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.unsigned_poly_loop.body p iter1 out1)
    (iter, out)

/-- [rime::coordinator::unsigned_poly]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.unsigned_poly
  (p : Array Std.I32 256#usize) : Result (Array Std.U32 256#usize) := do
  let out := Array.repeat 256#usize 0#u32
  coordinator.unsigned_poly_loop { start := 0#usize, «end» := 256#usize } p out

/-- [rime::coordinator::unsigned]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.unsigned_loop.body
  {N : Std.Usize} (v : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) N)) (Array (Array Std.U32 256#usize) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize v l
    let a1 ← coordinator.unsigned_poly a
    let a2 ← Array.update out l a1
    ok (cont (iter1, a2))

/-- [rime::coordinator::unsigned]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.unsigned_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (v : Slice (Array Std.I32 256#usize))
  (out : Array (Array Std.U32 256#usize) N) :
  Result (Array (Array Std.U32 256#usize) N)
  := do
  loop
    (fun (iter1, out1) => coordinator.unsigned_loop.body v iter1 out1)
    (iter, out)

/-- [rime::coordinator::unsigned]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.unsigned
  (N : Std.Usize) (v : Slice (Array Std.I32 256#usize)) (count : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) N)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat N a
  coordinator.unsigned_loop { start := 0#usize, «end» := count } v out

/-- [rime::coordinator::signature]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.signature
  (g : group.Group) (p : steer.Pick) (z : Slice (Array Std.I32 256#usize))
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let zq ← coordinator.unsigned 7#usize z g.row.level.l
  let s := alloc.vec.Vec.deref p.w1
  let w1 ← coordinator.unsigned 8#usize s g.row.level.k
  let i ← mldsa.params.Set.sig_len g.set
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (sig1, made) ←
    match g.public with
    | none => ok (sig, false)
    | some key =>
      do
      let a ← coordinator.unsigned_poly p.c
      let s1 := alloc.vec.Vec.deref p.ctilde
      let s2 ← lift (Array.to_slice zq)
      let s3 ← lift (Array.to_slice w1)
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
      let (made1, s5) ← mldsa.verify.PublicKey.assemble_for key a s1 s2 s3 s4
      let sig2 := deref_mut_back s5
      ok (sig2, made1)
  if made
  then
    let s1 := alloc.vec.Vec.deref g.pk
    let s2 := alloc.vec.Vec.deref sig1
    let b ← ext.verify_stock g.set s1 ctx msg s2
    if b
    then ok (some sig1)
    else ok none
  else ok none

/-- [rime::coordinator::is_quorum]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.is_quorum
  (row : params.Row) (s : Std.U16) (members : Slice Std.U16) :
  Result Bool
  := do
  let b ← core.slice.Slice.is_empty members
  if b
  then ok false
  else let i ← Slice.index_usize members 0#usize
       sets.quorum row.t row.n s i

/-- [rime::coordinator::handle_of]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.handle_of
  (b : Slice Std.U8) (j : Std.U16) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let r ← pack.Reader.new (Abort.Party j)
  let (r1, r2) ← pack.Reader.array 64#usize r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← pack.Reader.done r2 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual

/-- [rime::coordinator::handles_of]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.handles_of_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (members : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Bool × Abort) ((alloc.vec.Vec (Array Std.U8 64#usize))
    × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1, why))
  | some m =>
    if ok1
    then
      let v ← Slice.index_usize values m
      let s := alloc.vec.Vec.deref v
      let i ← Slice.index_usize members m
      let r ← coordinator.handle_of s i
      match r with
      | core.result.Result.Ok hd =>
        let out1 ← alloc.vec.Vec.push out hd
        ok (cont (iter1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, out, false, e))
    else ok (cont (iter1, out, false, why))

/-- [rime::coordinator::handles_of]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.handles_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (members : Slice Std.U16)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (ok1 : Bool) (why : Abort) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool × Abort)
  := do
  loop
    (fun (iter1, out1, ok2, why1) => coordinator.handles_of_loop.body values
      members iter1 out1 ok2 why1)
    (iter, out, ok1, why)

/-- [rime::coordinator::handles_of]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.handles_of
  (values : Slice (alloc.vec.Vec Std.U8)) (members : Slice Std.U16) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize)) Abort)
  := do
  let i := Slice.len members
  let (out, ok1, why) ←
    coordinator.handles_of_loop { start := 0#usize, «end» := i } values members
      (alloc.vec.Vec.new (Array Std.U8 64#usize)) true Abort.Refused
  if ok1
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err why)

/-- [rime::coordinator::put_handles]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.put_handles_loop.body
  (handles : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ← Slice.index_usize handles m
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::coordinator::put_handles]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.put_handles_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (handles : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.put_handles_loop.body handles iter1 out1)
    (iter, out)

/-- [rime::coordinator::put_handles]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.put_handles
  (out : alloc.vec.Vec Std.U8) (handles : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len handles
  coordinator.put_handles_loop { start := 0#usize, «end» := i } out handles

/-- [rime::coordinator::binding]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.binding
  (bound : Bool) (s : Std.U16) (handles : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if bound
  then
    let a ← lift (core.num.U16.to_le_bytes s)
    let s1 ← lift (Array.to_slice a)
    let out ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
        Std.U8) s1
    coordinator.put_handles out handles
  else ok (alloc.vec.Vec.new Std.U8)

/-- [rime::coordinator::commit_requests]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.commit_requests_loop.body
  (handles : Slice (Array Std.U8 64#usize))
  (salts : Slice (Array Std.U8 32#usize)) (tail : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ← Slice.index_usize handles m
    let s ← lift (Array.to_slice a)
    let a1 ← Slice.index_usize salts m
    let s1 ← lift (Array.to_slice a1)
    let v ← pack.join s s1
    let s2 := alloc.vec.Vec.deref v
    let v1 ← pack.join s2 tail
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [rime::coordinator::commit_requests]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.commit_requests_loop
  (iter : core.ops.range.Range Std.Usize)
  (handles : Slice (Array Std.U8 64#usize))
  (salts : Slice (Array Std.U8 32#usize)) (tail : Slice Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.commit_requests_loop.body handles salts
      tail iter1 out1)
    (iter, out)

/-- [rime::coordinator::commit_requests]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.commit_requests
  (handles : Slice (Array Std.U8 64#usize))
  (salts : Slice (Array Std.U8 32#usize)) (tail : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len handles
  coordinator.commit_requests_loop { start := 0#usize, «end» := i } handles
    salts tail (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime::coordinator::addressed]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.addressed_loop.body
  (handles : Slice (Array Std.U8 64#usize)) (tail : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a ← Slice.index_usize handles m
    let s ← lift (Array.to_slice a)
    let v ← pack.join s tail
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [rime::coordinator::addressed]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.addressed_loop
  (iter : core.ops.range.Range Std.Usize)
  (handles : Slice (Array Std.U8 64#usize)) (tail : Slice Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.addressed_loop.body handles tail iter1
      out1)
    (iter, out)

/-- [rime::coordinator::addressed]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.addressed
  (handles : Slice (Array Std.U8 64#usize)) (tail : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len handles
  coordinator.addressed_loop { start := 0#usize, «end» := i } handles tail
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime::coordinator::read_commit]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.read_commit
  (row : params.Row) (j : Std.U16) (b : Slice Std.U8)
  (all : coordinator.Commits) :
  Result ((core.result.Result Unit Abort) × coordinator.Commits)
  := do
  let r ← pack.Reader.new (Abort.Party j)
  let (r1, r2) ← pack.Reader.take r b 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← params.Row.part_len row
    let i1 ← i * row.attempts
    let (r3, r4) ← pack.Reader.take r2 b i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.take r4 b 64#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← pack.Reader.done r6 b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s := alloc.vec.Vec.deref val
          let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all.cms s
          let s1 := alloc.vec.Vec.deref val1
          let i2 ← params.Row.bits row
          let i3 ← row.level.k * row.attempts
          let v1 ← pack.take s1 i2 i3
          let v2 ← alloc.vec.Vec.push all.sws v1
          let v3 ← alloc.vec.Vec.push all.next val2
          ok (core.result.Result.Ok (), { cms := v, sws := v2, next := v3 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r8 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r8, all)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r7, all)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r5, all)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, all)

/-- [rime::coordinator::read_commits]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.read_commits_loop.body
  (row : params.Row) (members : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : coordinator.Commits)
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Commits ×
    Bool × Abort) (coordinator.Commits × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, ok1, why))
  | some m =>
    if ok1
    then
      let i ← Slice.index_usize members m
      let v ← Slice.index_usize values m
      let s := alloc.vec.Vec.deref v
      let (read, all1) ← coordinator.read_commit row i s all
      match read with
      | core.result.Result.Ok _ => ok (cont (iter1, all1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, all1, false, e))
    else ok (cont (iter1, all, false, why))

/-- [rime::coordinator::read_commits]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.read_commits_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (members : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (all : coordinator.Commits) (ok1 : Bool) (why : Abort) :
  Result (coordinator.Commits × Bool × Abort)
  := do
  loop
    (fun (iter1, all1, ok2, why1) => coordinator.read_commits_loop.body row
      members values iter1 all1 ok2 why1)
    (iter, all, ok1, why)

/-- [rime::coordinator::read_commits]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.read_commits
  (row : params.Row) (members : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (all : coordinator.Commits) :
  Result ((core.result.Result Unit Abort) × coordinator.Commits)
  := do
  let i := Slice.len members
  let (all1, ok1, why) ←
    coordinator.read_commits_loop { start := 0#usize, «end» := i } row members
      values all true Abort.Refused
  if ok1
  then ok (core.result.Result.Ok (), all1)
  else ok (core.result.Result.Err why, all1)

/-- [rime::coordinator::sum_of]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.sum_of_loop.body
  (sws : Slice (alloc.vec.Vec (Array Std.I32 256#usize))) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let v ← Slice.index_usize sws m
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let s2 ← pack.add_wrapped 1#i32 s bits s1
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1))

/-- [rime::coordinator::sum_of]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.sum_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (sws : Slice (alloc.vec.Vec (Array Std.I32 256#usize))) (bits : Std.U32)
  (sum : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => coordinator.sum_of_loop.body sws bits iter1 sum1)
    (iter, sum)

/-- [rime::coordinator::sum_of]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.sum_of
  (sws : Slice (alloc.vec.Vec (Array Std.I32 256#usize))) (bits : Std.U32)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let sum ← arith.zeros count
  let i := Slice.len sws
  coordinator.sum_of_loop { start := 0#usize, «end» := i } sws bits sum

/-- [rime::coordinator::seeds_of]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.seeds_of_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize values m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 48#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::coordinator::seeds_of]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.seeds_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.seeds_of_loop.body values iter1 out1)
    (iter, out)

/-- [rime::coordinator::seeds_of]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.seeds_of
  (values : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len values
  coordinator.seeds_of_loop { start := 0#usize, «end» := i } values
    (alloc.vec.Vec.new Std.U8)

/-- [rime::coordinator::put_tag]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.put_tag
  (out : alloc.vec.Vec Std.U8) (value : Slice Std.U8) (l : Std.Usize)
  (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if l != m
  then
    let i ← lift (core.convert.num.FromUsizeBool.from (m > l))
    let i1 ← m - i
    let i2 ← 32#usize * i1
    let «at» ← 48#usize + i2
    let i3 ← «at» + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) value { start := «at», «end» := i3 }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  else ok out

/-- [rime::coordinator::put_tags]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.put_tags_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize values l
    let s := alloc.vec.Vec.deref v
    let out1 ← coordinator.put_tag out s l m
    ok (cont (iter1, out1))

/-- [rime::coordinator::put_tags]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.put_tags_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.put_tags_loop.body values m iter1 out1)
    (iter, out)

/-- [rime::coordinator::put_tags]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.put_tags
  (out : alloc.vec.Vec Std.U8) (values : Slice (alloc.vec.Vec Std.U8))
  (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  coordinator.put_tags_loop { start := 0#usize, «end» := i } out values m

/-- [rime::coordinator::tag_requests]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.tag_requests_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (requests : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done requests)
  | some m =>
    let (v, index_mut_back) ← Slice.index_mut_usize requests m
    let v1 ← coordinator.put_tags v values m
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [rime::coordinator::tag_requests]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.tag_requests_loop
  (iter : core.ops.range.Range Std.Usize)
  (requests : Slice (alloc.vec.Vec Std.U8))
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, requests1) => coordinator.tag_requests_loop.body values iter1
      requests1)
    (iter, requests)

/-- [rime::coordinator::tag_requests]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.tag_requests
  (requests : Slice (alloc.vec.Vec Std.U8))
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len requests
  coordinator.tag_requests_loop { start := 0#usize, «end» := i } requests
    values

/-- [rime::coordinator::put_other]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.put_other
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (request : Slice Std.U8)
  (other : Bool) (tail : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  if other
  then let v ← pack.join request tail
       alloc.vec.Vec.push out v
  else ok out

/-- [rime::coordinator::others]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.others_loop.body
  (requests : Slice (alloc.vec.Vec Std.U8)) («local» : Std.Usize)
  (tail : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize requests m
    let s := alloc.vec.Vec.deref v
    let out1 ← coordinator.put_other out s (m != «local») tail
    ok (cont (iter1, out1))

/-- [rime::coordinator::others]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.others_loop
  (iter : core.ops.range.Range Std.Usize)
  (requests : Slice (alloc.vec.Vec Std.U8)) («local» : Std.Usize)
  (tail : Slice Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.others_loop.body requests «local» tail
      iter1 out1)
    (iter, out)

/-- [rime::coordinator::others]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.others
  (requests : Slice (alloc.vec.Vec Std.U8)) («local» : Std.Usize)
  (tail : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len requests
  coordinator.others_loop { start := 0#usize, «end» := i } requests «local»
    tail (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime::coordinator::count_picks]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.count_picks_loop.body
  (picks : Slice (Option steer.Pick)) (iter : core.ops.range.Range Std.Usize)
  (count : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let o1 ← Slice.index_usize picks k
    let b := core.option.Option.is_some o1
    let i ← lift (core.convert.num.FromU64Bool.from b)
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [rime::coordinator::count_picks]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.count_picks_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice (Option steer.Pick))
  (count : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, count1) => coordinator.count_picks_loop.body picks iter1
      count1)
    (iter, count)

/-- [rime::coordinator::count_picks]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.count_picks
  (picks : Slice (Option steer.Pick)) : Result Std.U64 := do
  let i := Slice.len picks
  coordinator.count_picks_loop { start := 0#usize, «end» := i } picks 0#u64

/-- [rime::coordinator::response]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.response
  (r : pack.Reader) (b : Slice Std.U8) (j : Std.U16) (bit : Std.U8)
  (picked : Bool) (l : Std.Usize) :
  Result ((core.result.Result (Option (alloc.vec.Vec (Array Std.I32
    256#usize))) Abort) × pack.Reader)
  := do
  if bit != 1#u8
  then ok (core.result.Result.Ok none, r)
  else
    if picked
    then
      let (r1, r2) ← pack.Reader.mod_q r b l
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (some val), r2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec (Array Std.I32 256#usize)))
            (core.convert.FromSame Abort) residual
        ok (r3, r2)
    else ok (core.result.Result.Err (Abort.Party j), r)

/-- [rime::coordinator::responses]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.responses_loop.body
  (b : Slice Std.U8) (j : Std.U16) (bits : Slice Std.U8)
  (picks : Slice (Option steer.Pick)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : pack.Reader)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32 256#usize))))
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Reader ×
    (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32 256#usize)))) × Bool ×
    Abort) (pack.Reader × (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
    256#usize)))) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, out, ok1, why))
  | some k =>
    if ok1
    then
      let i ← Slice.index_usize bits k
      let o1 ← Slice.index_usize picks k
      let b1 := core.option.Option.is_some o1
      let (r1, r2) ← coordinator.response r b j i b1 l
      match r1 with
      | core.result.Result.Ok z =>
        let out1 ← alloc.vec.Vec.push out z
        ok (cont (iter1, r2, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, r2, out, false, e))
    else ok (cont (iter1, r, out, false, why))

/-- [rime::coordinator::responses]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.responses_loop
  (iter : core.ops.range.Range Std.Usize) (r : pack.Reader) (b : Slice Std.U8)
  (j : Std.U16) (bits : Slice Std.U8) (picks : Slice (Option steer.Pick))
  (l : Std.Usize)
  (out : alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32 256#usize))))
  (ok1 : Bool) (why : Abort) :
  Result (pack.Reader × (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
    256#usize)))) × Bool × Abort)
  := do
  loop
    (fun (iter1, r1, out1, ok2, why1) => coordinator.responses_loop.body b j
      bits picks l iter1 r1 out1 ok2 why1)
    (iter, r, out, ok1, why)

/-- [rime::coordinator::responses]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.responses
  (r : pack.Reader) (b : Slice Std.U8) (j : Std.U16) (bits : Slice Std.U8)
  (picks : Slice (Option steer.Pick)) (l : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec (Array
    Std.I32 256#usize)))) Abort) × pack.Reader)
  := do
  let i := Slice.len bits
  let (r1, out, ok1, why) ←
    coordinator.responses_loop { start := 0#usize, «end» := i } r b j bits
      picks l (alloc.vec.Vec.new (Option (alloc.vec.Vec (Array Std.I32
      256#usize)))) true Abort.Refused
  if ok1
  then ok (core.result.Result.Ok out, r1)
  else ok (core.result.Result.Err why, r1)

/-- [rime::coordinator::answered]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.answered_loop.body
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (every : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done every)
  | some m =>
    let v ← Slice.index_usize all m
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec (Array Std.I32 256#usize)))) v k
    let b := core.option.Option.is_some o1
    ok (cont (iter1, every && b))

/-- [rime::coordinator::answered]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.answered_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (k : Std.Usize) (every : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, every1) => coordinator.answered_loop.body all k iter1 every1)
    (iter, every)

/-- [rime::coordinator::answered]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.answered
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (k : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len all
  coordinator.answered_loop { start := 0#usize, «end» := i } all k true

/-- [rime::coordinator::count_answered]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.count_answered_loop.body
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (iter : core.ops.range.Range Std.Usize) (count : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let b ← coordinator.answered all k
    let i ← lift (core.convert.num.FromU64Bool.from b)
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [rime::coordinator::count_answered]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.count_answered_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (count : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, count1) => coordinator.count_answered_loop.body all iter1
      count1)
    (iter, count)

/-- [rime::coordinator::count_answered]:
    Source: 'rime/src/coordinator.rs' -/
@[reducible]
def _root_.rime.coordinator.count_answered
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (attempts : Std.Usize) :
  Result Std.U64
  := do
  coordinator.count_answered_loop { start := 0#usize, «end» := attempts } all
    0#u64

/-- [rime::coordinator::add_answer]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.add_answer
  (z : Option (alloc.vec.Vec (Array Std.I32 256#usize)))
  (sum : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  match z with
  | none => ok sum
  | some z1 => let s := alloc.vec.Vec.deref z1
               arith.add_mod 1#i32 s sum

/-- [rime::coordinator::add_answers]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.add_answers_loop.body
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let v ← Slice.index_usize all m
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec (Array Std.I32 256#usize)))) v k
    let sum1 ← coordinator.add_answer o1 sum
    ok (cont (iter1, sum1))

/-- [rime::coordinator::add_answers]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.add_answers_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (k : Std.Usize) (sum : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => coordinator.add_answers_loop.body all k iter1 sum1)
    (iter, sum)

/-- [rime::coordinator::add_answers]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.add_answers
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (k : Std.Usize) (sum : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len all
  coordinator.add_answers_loop { start := 0#usize, «end» := i } all k sum

/-- [rime::coordinator::all_picked]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.all_picked_loop.body
  (bits : Slice Std.U8) (picks : Slice (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some k =>
    let i ← Slice.index_usize bits k
    let b : Bool ←
      if i = 0#u8
      then ok true
      else
        do
        let o1 ← Slice.index_usize picks k
        ok (core.option.Option.is_some o1)
    ok (cont (iter1, fine && b))

/-- [rime::coordinator::all_picked]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.all_picked_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (picks : Slice (Option steer.Pick)) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => coordinator.all_picked_loop.body bits picks iter1
      fine1)
    (iter, fine)

/-- [rime::coordinator::all_picked]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.all_picked
  (bits : Slice Std.U8) (picks : Slice (Option steer.Pick)) : Result Bool := do
  let i := Slice.len bits
  coordinator.all_picked_loop { start := 0#usize, «end» := i } bits picks true

/-- [rime::coordinator::and_bits]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.and_bits_loop.body
  (bits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (wanted1 : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wanted1)
  | some k =>
    let i ← Slice.index_usize bits k
    let i1 ← Slice.index_usize wanted1 k
    let i2 ← lift (i1 &&& i)
    let s ← Slice.update wanted1 k i2
    ok (cont (iter1, s))

/-- [rime::coordinator::and_bits]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.and_bits_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (wanted1 : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, wanted2) => coordinator.and_bits_loop.body bits iter1 wanted2)
    (iter, wanted1)

/-- [rime::coordinator::and_bits]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.and_bits
  (bits : Slice Std.U8) (wanted1 : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len bits
  coordinator.and_bits_loop { start := 0#usize, «end» := i } bits wanted1

/-- [rime::coordinator::read_bits]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.read_bits
  (b : Slice Std.U8) (j : Std.U16) (picks : Slice (Option steer.Pick))
  (wanted1 : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice Std.U8))
  := do
  let r ← pack.Reader.new (Abort.Party j)
  let i := Slice.len wanted1
  let (r1, r2) ← pack.Reader.codes r b 1#usize i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← pack.Reader.done r2 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref val
      let b1 ← coordinator.all_picked s picks
      if b1
      then
        let s1 := alloc.vec.Vec.deref val
        let wanted2 ← coordinator.and_bits s1 wanted1
        ok (core.result.Result.Ok (), wanted2)
      else ok (core.result.Result.Err (Abort.Party j), wanted1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r4, wanted1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, wanted1)

/-- [rime::coordinator::read_all_bits]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.read_all_bits_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (members : Slice Std.U16)
  (picks : Slice (Option steer.Pick)) (iter : core.ops.range.Range Std.Usize)
  (wanted1 : Slice Std.U8) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) × Bool
    × Abort) ((Slice Std.U8) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wanted1, ok1, why))
  | some m =>
    if ok1
    then
      let v ← Slice.index_usize values m
      let s := alloc.vec.Vec.deref v
      let i ← Slice.index_usize members m
      let (read, wanted2) ← coordinator.read_bits s i picks wanted1
      match read with
      | core.result.Result.Ok _ => ok (cont (iter1, wanted2, true, why))
      | core.result.Result.Err e => ok (cont (iter1, wanted2, false, e))
    else ok (cont (iter1, wanted1, false, why))

/-- [rime::coordinator::read_all_bits]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.read_all_bits_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (members : Slice Std.U16)
  (picks : Slice (Option steer.Pick)) (wanted1 : Slice Std.U8) (ok1 : Bool)
  (why : Abort) :
  Result ((Slice Std.U8) × Bool × Abort)
  := do
  loop
    (fun (iter1, wanted2, ok2, why1) => coordinator.read_all_bits_loop.body
      values members picks iter1 wanted2 ok2 why1)
    (iter, wanted1, ok1, why)

/-- [rime::coordinator::read_all_bits]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.read_all_bits
  (values : Slice (alloc.vec.Vec Std.U8)) (members : Slice Std.U16)
  (picks : Slice (Option steer.Pick)) (wanted1 : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice Std.U8))
  := do
  let i := Slice.len members
  let (wanted2, ok1, why) ←
    coordinator.read_all_bits_loop { start := 0#usize, «end» := i } values
      members picks wanted1 true Abort.Refused
  if ok1
  then ok (core.result.Result.Ok (), wanted2)
  else ok (core.result.Result.Err why, wanted2)

/-- [rime::coordinator::count_ones]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.count_ones_loop.body
  (bits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (count : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let i ← Slice.index_usize bits k
    let i1 ← lift (core.convert.num.FromU64U8.from i)
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [rime::coordinator::count_ones]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.count_ones_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (count : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, count1) => coordinator.count_ones_loop.body bits iter1 count1)
    (iter, count)

/-- [rime::coordinator::count_ones]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.count_ones (bits : Slice Std.U8) : Result Std.U64 := do
  let i := Slice.len bits
  coordinator.count_ones_loop { start := 0#usize, «end» := i } bits 0#u64

/-- [rime::coordinator::first_four]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.first_four_loop.body
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.Usize) (Std.Usize × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (count, bits))
  | some k =>
    let i ← lift (core.convert.num.FromU8Bool.from (count < 4#usize))
    let i1 ← Slice.index_usize bits k
    let i2 ← lift (i1 &&& i)
    let bits1 ← Slice.update bits k i2
    let i3 ← Slice.index_usize bits1 k
    let i4 ← lift (core.convert.num.FromUsizeU8.from i3)
    let count1 ← count + i4
    ok (cont (iter1, bits1, count1))

/-- [rime::coordinator::first_four]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.first_four_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (count : Std.Usize) :
  Result (Std.Usize × (Slice Std.U8))
  := do
  loop
    (fun (iter1, bits1, count1) => coordinator.first_four_loop.body iter1 bits1
      count1)
    (iter, bits, count)

/-- [rime::coordinator::first_four]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.first_four
  (bits : Slice Std.U8) : Result (Std.Usize × (Slice Std.U8)) := do
  let i := Slice.len bits
  coordinator.first_four_loop { start := 0#usize, «end» := i } bits 0#usize

/-- [rime::coordinator::{rime::coordinator::Session}::begin]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.begin
  (g : group.Group) (s : Std.U16) (handles : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize)) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let members ← sets.members s
  let s1 := alloc.vec.Vec.deref members
  let b ← coordinator.is_quorum g.row s s1
  if b
  then
    let i := Slice.len handles
    let i1 := alloc.vec.Vec.len members
    if i != i1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i2 := Slice.len salts
      let i3 := alloc.vec.Vec.len members
      if i2 != i3
      then ok (core.result.Result.Err Abort.Refused)
      else
        let s2 := alloc.vec.Vec.deref members
        let r ← coordinator.handles_of handles s2
        let r1 ← pack.heard r handles
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s3 := alloc.vec.Vec.deref val
          let s4 := alloc.vec.Vec.deref val
          let v ← coordinator.binding g.row.bound s s4
          let s5 := alloc.vec.Vec.deref v
          let requests ← coordinator.commit_requests s3 salts s5
          ok (core.result.Result.Ok
            ({
               gid := g.gid,
               stage := 0#u8,
               bound := g.row.bound,
               s,
               members,
               handles := val,
               cms := (alloc.vec.Vec.new Std.U8),
               sws :=
                 (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I32 256#usize))),
               sum := (alloc.vec.Vec.new Std.U8),
               ctx := (alloc.vec.Vec.new Std.U8),
               msg := (alloc.vec.Vec.new Std.U8),
               picks := (alloc.vec.Vec.new (Option steer.Pick)),
               wanted := (alloc.vec.Vec.new Std.U8),
               «local» := 0#usize,
               waiting := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
               made := 0#u64,
               passed := 0#u64
             }, requests))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime::coordinator::{rime::coordinator::Session}::is_bound]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.is_bound
  (self : coordinator.Session) : Result Bool := do
  ok self.bound

/-- [rime::coordinator::{rime::coordinator::Session}::members]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.impl.members
  (self : coordinator.Session) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.members)

/-- [rime::coordinator::{rime::coordinator::Session}::attempts]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.attempts
  (self : coordinator.Session) : Result (Std.U64 × Std.U64) := do
  ok (self.made, self.passed)

/-- [rime::coordinator::{rime::coordinator::Session}::ready]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.ready
  (self : coordinator.Session) (stage : Std.U8) (values : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  if self.stage != stage
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i := alloc.vec.Vec.len self.members
    if values != i
    then ok (core.result.Result.Err Abort.Refused)
    else ok (core.result.Result.Ok ())

/-- [rime::coordinator::{rime::coordinator::Session}::ready_for]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.ready_for
  (self : coordinator.Session) (g : group.Group) (stage : Std.U8)
  (values : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let s ← lift (Array.to_slice self.gid)
  let s1 ← lift (Array.to_slice g.gid)
  let b ← wipe.same s s1
  if b
  then coordinator.Session.ready self stage values
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime::coordinator::{rime::coordinator::Session}::committed]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.committed
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.ready_for self g 0#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.members
    let (r1, all) ←
      coordinator.read_commits g.row s values
        {
          cms := (alloc.vec.Vec.new Std.U8),
          sws := (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I32 256#usize))),
          next := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        }
    let r2 ← pack.heard r1 values
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let bits ← params.Row.bits g.row
      let s1 := alloc.vec.Vec.deref all.sws
      let i1 ← g.row.level.k * g.row.attempts
      let v ← coordinator.sum_of s1 bits i1
      let s2 := alloc.vec.Vec.deref v
      let sum ← pack.put (alloc.vec.Vec.new Std.U8) s2 bits
      ok (core.result.Result.Ok all.next,
        { self with stage := 1#u8, cms := all.cms, sws := all.sws, sum })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r3, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, self)

/-- [rime::coordinator::{rime::coordinator::Session}::reveal]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.reveal
  (self : coordinator.Session) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i1 := alloc.vec.Vec.len self.members
    let r ← coordinator.Session.ready self 1#u8 i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 ctx
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 msg
      let a ← lift (core.num.U16.to_le_bytes self.s)
      let s ← lift (Array.to_slice a)
      let s1 := alloc.vec.Vec.deref self.cms
      let tail ← pack.join s s1
      let s2 := alloc.vec.Vec.deref self.sum
      let tail1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tail s2
      let i2 := Slice.len ctx
      let i3 ← lift (UScalar.cast .U8 i2)
      let tail2 ← alloc.vec.Vec.push tail1 i3
      let tail3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tail2 ctx
      let tail4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tail3 msg
      let s3 := alloc.vec.Vec.deref self.handles
      let s4 := alloc.vec.Vec.deref tail4
      let v2 ← coordinator.addressed s3 s4
      ok (core.result.Result.Ok v2,
        { self with stage := 2#u8, ctx := v, msg := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self)

/-- [rime::coordinator::{rime::coordinator::Session}::reveal_len]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.reveal_len
  (self : coordinator.Session) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.members
  let i1 ← i - 1#usize
  let i2 ← 32#usize * i1
  let i3 ← lift (core.convert.num.FromUsizeBool.from self.bound)
  let i4 ← i2 * i3
  48#usize + i4

/-- [rime::coordinator::{rime::coordinator::Session}::opens]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.opens
  (self : coordinator.Session) (g : group.Group) (m : Std.Usize)
  (value : Slice Std.U8) :
  Result (core.result.Result (wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      self.members m
  let i1 := Slice.len value
  let i2 ← coordinator.Session.reveal_len self
  if i1 != i2
  then ok (core.result.Result.Err (Abort.Party i))
  else
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        self.members m
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) value
        { «end» := 48#usize }
    let stream ← session.opened g i3 s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        stream { «end» := 64#usize }
    let i4 ← 64#usize * m
    let i5 ← 64#usize * m
    let i6 ← i5 + 64#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.cms { start := i4, «end» := i6 }
    let b ← wipe.same s1 s2
    if b
    then
      let bits ← params.Row.bits g.row
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (Array Std.I32 256#usize))) self.sws m
      let high ←
        alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
          core.clone.CloneI32) v
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) stream { start := 64#usize }
      let i7 := alloc.vec.Vec.len high
      let v1 ← pack.take s3 bits i7
      let s4 := alloc.vec.Vec.deref v1
      let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut high)
      let s6 ← pack.add_wrapped (-1)#i32 s4 bits s5
      let high1 := deref_mut_back s6
      let s7 := alloc.vec.Vec.deref high1
      let b1 ← pack.below s7 1024#i32
      if b1
      then ok (core.result.Result.Ok stream)
      else ok (core.result.Result.Err (Abort.Party i))
    else ok (core.result.Result.Err (Abort.Party i))

/-- [rime::coordinator::{rime::coordinator::Session}::pads]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.Session.pads_loop.body
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (ok1 : Bool)
  (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (wipe.Wiped (alloc.vec.Vec Std.U8))) × Bool × Abort) ((alloc.vec.Vec
    (wipe.Wiped (alloc.vec.Vec Std.U8))) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1, why))
  | some m =>
    if ok1
    then
      let v ← Slice.index_usize values m
      let s := alloc.vec.Vec.deref v
      let r ← coordinator.Session.opens self g m s
      match r with
      | core.result.Result.Ok pad =>
        let out1 ← alloc.vec.Vec.push out pad
        ok (cont (iter1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, out, false, e))
    else ok (cont (iter1, out, false, why))

/-- [rime::coordinator::{rime::coordinator::Session}::pads]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.Session.pads_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (ok1 : Bool)
  (why : Abort) :
  Result ((alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × Bool × Abort)
  := do
  loop
    (fun (iter1, out1, ok2, why1) => coordinator.Session.pads_loop.body self g
      values iter1 out1 ok2 why1)
    (iter, out, ok1, why)

/-- [rime::coordinator::{rime::coordinator::Session}::pads]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.pads
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let i := Slice.len values
  let (out, ok1, why) ←
    coordinator.Session.pads_loop { start := 0#usize, «end» := i } self g
      values (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8))) true
      Abort.Refused
  if ok1
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err why)

/-- [rime::coordinator::{rime::coordinator::Session}::open_clear]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.open_clear
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U8))) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) Abort)
  := do
  let r ← coordinator.Session.pads self g values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.handles
    let v ← coordinator.seeds_of values
    let s1 := alloc.vec.Vec.deref v
    let requests ← coordinator.addressed s s1
    if self.bound
    then
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut requests)
      let s3 ← coordinator.tag_requests s2 values
      let requests1 := deref_mut_back s3
      ok (core.result.Result.Ok (val, requests1))
    else ok (core.result.Result.Ok (val, requests))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec
      (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual

/-- [rime::coordinator::{rime::coordinator::Session}::open_all]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.open_all
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U8))) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) Abort)
  := do
  if self.bound
  then
    let s := alloc.vec.Vec.deref self.members
    let bad ← gate.misfit s values
    if bad != 0#u16
    then ok (core.result.Result.Err (Abort.Party bad))
    else
      let v ← gate.clear_values values
      let s1 := alloc.vec.Vec.deref v
      let r ← coordinator.Session.open_clear self g s1
      match r with
      | core.result.Result.Ok _ => ok r
      | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Nobody)
  else coordinator.Session.open_clear self g values

/-- [rime::coordinator::{rime::coordinator::Session}::test_early]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.test_early
  (self : coordinator.Session) (g : group.Group) (own : Std.U16)
  (value : Slice Std.U8) (len : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i := alloc.vec.Vec.len self.members
  let r ← coordinator.Session.ready_for self g 2#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← sets.has self.s own
    if b
    then
      let i1 := Slice.len value
      if i1 != len
      then let a ← pack.sender own value
           ok (core.result.Result.Err a)
      else
        if self.bound
        then ok (core.result.Result.Ok ())
        else
          let i2 ← sets.place self.s own
          let r1 ← coordinator.Session.opens self g i2 value
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok ())
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [rime::coordinator::{rime::coordinator::Session}::revealed]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.revealed
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.ready_for self g 2#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if g.row.wanted
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let r1 ← coordinator.Session.open_all self g values
      let r2 ← pack.heard r1 values
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (pads, requests) := val
        let s := alloc.vec.Vec.deref self.ctx
        let s1 := alloc.vec.Vec.deref self.msg
        let a ← group.Group.mu g s s1
        let s2 := alloc.vec.Vec.deref self.sum
        let s3 := alloc.vec.Vec.deref pads
        let picks ← session.steer_all g a s2 s3
        let s4 := alloc.vec.Vec.deref picks
        let b ← session.some s4
        if b
        then
          let s5 := alloc.vec.Vec.deref picks
          let i1 ← coordinator.count_picks s5
          let i2 ← self.made + i1
          ok (core.result.Result.Ok requests,
            { self with stage := 3#u8, picks, made := i2 })
        else ok (core.result.Result.Err Abort.Nobody, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (r3, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, self)

/-- [rime::coordinator::{rime::coordinator::Session}::revealed_first]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.revealed_first
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) («local» : Std.U16) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.ready_for self g 2#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← sets.has self.s «local»
    if g.row.wanted && b
    then
      let r1 ← coordinator.Session.open_all self g values
      let r2 ← pack.heard r1 values
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (_, requests) := val
        let i1 ← sets.place self.s «local»
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) requests i1
        let s := alloc.vec.Vec.deref v
        let v1 ← alloc.vec.from_elem core.clone.CloneU8 1#u8 g.row.attempts
        let s1 := alloc.vec.Vec.deref v1
        let v2 ← pack.put_codes s1 1#usize
        let s2 := alloc.vec.Vec.deref v2
        let v3 ← pack.join s s2
        ok (core.result.Result.Ok v3,
          { self with stage := 6#u8, «local» := i1, waiting := requests })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self)
    else ok (core.result.Result.Err Abort.Refused, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime::coordinator::{rime::coordinator::Session}::steered]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.steered
  (self : coordinator.Session) (g : group.Group) (picks : wanted.Picks) :
  Result Bool
  := do
  let s ← lift (Array.to_slice picks.mu)
  let s1 := alloc.vec.Vec.deref self.ctx
  let s2 := alloc.vec.Vec.deref self.msg
  let a ← group.Group.mu g s1 s2
  let s3 ← lift (Array.to_slice a)
  let b ← wipe.same s s3
  let s4 := alloc.vec.Vec.deref picks.cms
  let s5 := alloc.vec.Vec.deref self.cms
  let b1 ← wipe.same s4 s5
  let s6 := alloc.vec.Vec.deref picks.sum
  let s7 := alloc.vec.Vec.deref self.sum
  let b2 ← wipe.same s6 s7
  ok ((b && b1) && b2)

/-- [rime::coordinator::{rime::coordinator::Session}::follow]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.follow
  (self : coordinator.Session) (g : group.Group) (value : Slice Std.U8)
  (picks : wanted.Picks) :
  Result ((core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    Abort) × coordinator.Session)
  := do
  let i := alloc.vec.Vec.len self.members
  let r ← coordinator.Session.ready_for self g 6#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← lift (Array.to_slice picks.gid)
    let s1 ← lift (Array.to_slice g.gid)
    let b ← wipe.same s s1
    if b
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          self.members self.local
      let refusal ← pack.sender i1 value
      let r1 ← wanted.read_want value 0#usize g.row.attempts refusal
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b1 ← coordinator.Session.steered self g picks
        if b1
        then
          let s2 := alloc.vec.Vec.deref val
          let s3 := alloc.vec.Vec.deref picks.all
          let b2 ← coordinator.all_picked s2 s3
          if b2
          then
            let s4 := alloc.vec.Vec.deref picks.all
            let i2 ← coordinator.count_picks s4
            let i3 ← self.made + i2
            let s5 := alloc.vec.Vec.deref val
            let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut picks.all)
            let s7 ← wanted.keep s5 s6
            let all := deref_mut_back s7
            let s8 := alloc.vec.Vec.deref val
            let i4 ← coordinator.count_ones s8
            if i4 = 0#u64
            then
              ok (core.result.Result.Ok none,
                { self with stage := 5#u8, picks := all, made := i3 })
            else
              let s9 := alloc.vec.Vec.deref self.waiting
              let s10 := alloc.vec.Vec.deref val
              let v ← pack.put_codes s10 1#usize
              let s11 := alloc.vec.Vec.deref v
              let v1 ← coordinator.others s9 self.local s11
              ok (core.result.Result.Ok (some v1),
                { self with stage := 3#u8, picks := all, made := i3 })
          else ok (core.result.Result.Err refusal, self)
        else ok (core.result.Result.Err refusal, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
        ok (r2, self)
    else ok (core.result.Result.Err Abort.Refused, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (core.convert.FromSame
        Abort) residual
    ok (r1, self)

/-- [rime::coordinator::{rime::coordinator::Session}::listed]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.listed
  (self : coordinator.Session) (g : group.Group) (r : pack.Reader)
  (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × pack.Reader)
  := do
  if self.stage = 3#u8
  then pack.Reader.codes r b 1#usize g.row.attempts
  else
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.wanted
    ok (core.result.Result.Ok v, r)

/-- [rime::coordinator::{rime::coordinator::Session}::answers]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.answers
  (self : coordinator.Session) (g : group.Group) (m : Std.Usize)
  (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec (Array
    Std.I32 256#usize)))) Abort)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      self.members m
  let r ← pack.Reader.new (Abort.Party i)
  let (r1, r2) ← coordinator.Session.listed self g r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        self.members m
    let s := alloc.vec.Vec.deref val
    let s1 := alloc.vec.Vec.deref self.picks
    let (r3, r4) ← coordinator.responses r2 b i1 s s1 g.row.level.l
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pack.Reader.done r4 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok val1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32 256#usize))))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32 256#usize))))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32 256#usize))))
      (core.convert.FromSame Abort) residual

/-- [rime::coordinator::{rime::coordinator::Session}::all_answers]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.Session.all_answers_loop.body
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32 256#usize))))) × Bool
    × Abort) ((alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec (Array
    Std.I32 256#usize))))) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1, why))
  | some m =>
    if ok1
    then
      let v ← Slice.index_usize values m
      let s := alloc.vec.Vec.deref v
      let r ← coordinator.Session.answers self g m s
      match r with
      | core.result.Result.Ok x =>
        let out1 ← alloc.vec.Vec.push out x
        ok (cont (iter1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, out, false, e))
    else ok (cont (iter1, out, false, why))

/-- [rime::coordinator::{rime::coordinator::Session}::all_answers]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.Session.all_answers_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (g : group.Group) (values : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (ok1 : Bool) (why : Abort) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
    256#usize))))) × Bool × Abort)
  := do
  loop
    (fun (iter1, out1, ok2, why1) => coordinator.Session.all_answers_loop.body
      self g values iter1 out1 ok2 why1)
    (iter, out, ok1, why)

/-- [rime::coordinator::{rime::coordinator::Session}::all_answers]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.all_answers
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Option
    (alloc.vec.Vec (Array Std.I32 256#usize))))) Abort)
  := do
  let i := Slice.len values
  let (out, ok1, why) ←
    coordinator.Session.all_answers_loop { start := 0#usize, «end» := i } self
      g values (alloc.vec.Vec.new (alloc.vec.Vec (Option (alloc.vec.Vec (Array
      Std.I32 256#usize))))) true Abort.Refused
  if ok1
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err why)

/-- [rime::coordinator::{rime::coordinator::Session}::combine_at]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.combine_at
  (self : coordinator.Session) (g : group.Group)
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (k : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← coordinator.answered all k
  if b
  then
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        steer.Pick)) self.picks k
    match o with
    | none => ok none
    | some p =>
      let z ← arith.zeros g.row.level.l
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
      let s1 ← coordinator.add_answers all k s
      let v ← steer.offset g.row.level p.shift
      let s2 := alloc.vec.Vec.deref v
      let z1 := deref_mut_back s1
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z1)
      let s4 ← arith.add_mod 1#i32 s2 s3
      let z2 := deref_mut_back1 s4
      let s5 := alloc.vec.Vec.deref z2
      let s6 := alloc.vec.Vec.deref self.ctx
      let s7 := alloc.vec.Vec.deref self.msg
      coordinator.signature g p s5 s6 s7
  else ok none

/-- [rime::coordinator::{rime::coordinator::Session}::combine]: loop body 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.rime.coordinator.Session.combine_loop.body
  (self : coordinator.Session) (g : group.Group)
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (iter : core.ops.range.Range Std.Usize)
  (found : Option (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    (alloc.vec.Vec Std.U8))) (Option (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let b := core.option.Option.is_none found
    if b
    then
      let found1 ← coordinator.Session.combine_at self g all k
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [rime::coordinator::{rime::coordinator::Session}::combine]: loop 0:
    Source: 'rime/src/coordinator.rs' -/
@[rust_loop]
def _root_.rime.coordinator.Session.combine_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Session)
  (g : group.Group)
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (found : Option (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, found1) => coordinator.Session.combine_loop.body self g all
      iter1 found1)
    (iter, found)

/-- [rime::coordinator::{rime::coordinator::Session}::combine]:
    Source: 'rime/src/coordinator.rs' -/
@[reducible]
def _root_.rime.coordinator.Session.combine
  (self : coordinator.Session) (g : group.Group)
  (all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec (Array Std.I32
  256#usize))))) (attempts : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  coordinator.Session.combine_loop { start := 0#usize, «end» := attempts } self
    g all none

/-- [rime::coordinator::{rime::coordinator::Session}::signed]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.signed
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let f ← params.Row.form g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Masked
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i := Slice.len values
    let r ← coordinator.Session.ready_for self g 3#u8 i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r1 ← coordinator.Session.all_answers self g values
      let r2 ← pack.heard r1 values
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let i1 ← coordinator.count_answered s g.row.attempts
        let i2 ← self.passed + i1
        let s1 := alloc.vec.Vec.deref val
        let o ←
          coordinator.Session.combine { self with stage := 5#u8, passed := i2 }
            g s1 g.row.attempts
        ok (core.result.Result.Ok o, { self with stage := 5#u8, passed := i2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self)

/-- [rime::coordinator::{rime::coordinator::Session}::flagged]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.flagged
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    Abort) × coordinator.Session)
  := do
  let f ← params.Row.form g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Flags
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let i := Slice.len values
    let r ← coordinator.Session.ready_for self g 3#u8 i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let wanted1 ← alloc.vec.from_elem core.clone.CloneU8 1#u8 g.row.attempts
      let s := alloc.vec.Vec.deref self.members
      let s1 := alloc.vec.Vec.deref self.picks
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut wanted1)
      let (r1, s3) ← coordinator.read_all_bits values s s1 s2
      let r2 ← pack.heard r1 values
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let wanted2 := deref_mut_back s3
        let s4 := alloc.vec.Vec.deref wanted2
        let i1 ← coordinator.count_ones s4
        let i2 ← self.passed + i1
        let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut wanted2)
        let (count, s6) ← coordinator.first_four s5
        let wanted3 := deref_mut_back1 s6
        let s7 := alloc.vec.Vec.deref wanted3
        let list ← pack.put_codes s7 1#usize
        if count = 0#usize
        then
          ok (core.result.Result.Ok none,
            { self with stage := 4#u8, wanted := wanted3, passed := i2 })
        else
          let s8 := alloc.vec.Vec.deref self.handles
          let s9 := alloc.vec.Vec.deref list
          let v ← coordinator.addressed s8 s9
          ok (core.result.Result.Ok (some v),
            { self with stage := 4#u8, wanted := wanted3, passed := i2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame Abort) residual
      ok (r1, self)

/-- [rime::coordinator::{rime::coordinator::Session}::responded]:
    Source: 'rime/src/coordinator.rs' -/
def _root_.rime.coordinator.Session.responded
  (self : coordinator.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    coordinator.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.ready_for self g 4#u8 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← coordinator.Session.all_answers self g values
    let r2 ← pack.heard r1 values
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let o ←
        coordinator.Session.combine { self with stage := 5#u8 } g s
          g.row.attempts
      ok (core.result.Result.Ok o, { self with stage := 5#u8 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r3, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

end rime
