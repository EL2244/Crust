-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.Subfield
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.OuterEmbed
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::embed::U]
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.outer.embed.U : field.E 4#usize :=
  Array.make 4#usize [
    10257401537264191420#u64, 3089120760457319391#u64,
    12301028380913476640#u64, 13849806263124737010#u64
    ]

/-- [aggregate_verify::outer::embed::iota]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.iota (z : subfield.S2) : Result (field.E 4#usize) := do
  let i ← Array.index_usize z 0#usize
  let e ← field.E.from_k 4#usize i
  let i1 ← Array.index_usize z 1#usize
  let e1 ← field.E.mul_k outer.embed.U i1
  field.E.Insts.CoreOpsArithAddEE.add e e1

/-- [aggregate_verify::outer::embed::dot_k]: loop body 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.dot_k_loop.body
  (a : Slice subfield.S2) (k : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (s : subfield.Wide2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.Wide2)
    subfield.Wide2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 ← Slice.index_usize a i
    let i1 ← Slice.index_usize k i
    let s2 ← subfield.Wide2.add_mul_k s s1 i1
    ok (cont (iter1, s2))

/-- [aggregate_verify::outer::embed::dot_k]: loop 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.dot_k_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice subfield.S2)
  (k : Slice Std.U64) (s : subfield.Wide2) :
  Result subfield.Wide2
  := do
  loop
    (fun (iter1, s1) => outer.embed.dot_k_loop.body a k iter1 s1)
    (iter, s)

/-- [aggregate_verify::outer::embed::dot_k]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.dot_k
  (a : Slice subfield.S2) (k : Slice Std.U64) : Result subfield.S2 := do
  let s ← subfield.Wide2.zero
  let i := Slice.len a
  let i1 := Slice.len k
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let s1 ← outer.embed.dot_k_loop { start := 0#usize, «end» := i2 } a k s
  subfield.Wide2.reduce s1

/-- [aggregate_verify::outer::embed::{aggregate_verify::outer::embed::Lam}::of]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.Lam.of
  (self : outer.embed.Lam) (e : field.E 4#usize) : Result subfield.S2 := do
  let s ← lift (Array.to_slice self)
  let s1 ← lift (Array.to_slice e)
  outer.embed.dot_k s s1

/-- [aggregate_verify::outer::embed::P1]
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.outer.embed.P1 : Array subfield.S2 2#usize :=
  Array.make 2#usize [
    Array.make 2#usize [ 1796819431308284900#u64, 9223372036854775821#u64 ],
    Array.make 2#usize [ 6720948055346425207#u64, 4626434226269961215#u64 ]
    ]

/-- [aggregate_verify::outer::embed::P0]
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.outer.embed.P0 : Array subfield.S2 2#usize :=
  Array.make 2#usize [
    Array.make 2#usize [ 14250169532729493868#u64, 13849806263124737010#u64 ],
    Array.make 2#usize [ 4176703154516869863#u64, 4626434226269961214#u64 ]
    ]

/-- [aggregate_verify::outer::embed::parts]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.parts
  (e : field.E 4#usize) : Result (Array subfield.S2 2#usize) := do
  let i ← Array.index_usize e 0#usize
  let s ← lift (Array.to_slice outer.embed.P0)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) e
      { start := 2#usize }
  let s2 ← outer.embed.dot_k s s1
  let s3 ←
    subfield.S2.Insts.CoreOpsArithAddS2S2.add (Array.make 2#usize [ i, 0#u64 ])
      s2
  let i1 ← Array.index_usize e 1#usize
  let s4 ← lift (Array.to_slice outer.embed.P1)
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) e
      { start := 2#usize }
  let s6 ← outer.embed.dot_k s4 s5
  let s7 ←
    subfield.S2.Insts.CoreOpsArithAddS2S2.add
      (Array.make 2#usize [ i1, 0#u64 ]) s6
  ok (Array.make 2#usize [ s3, s7 ])

/-- [aggregate_verify::outer::embed::{aggregate_verify::outer::embed::Lam}::new]: loop body 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.Lam.new_loop.body
  (rho : subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (v : Array subfield.S2 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array subfield.S2
    4#usize)) (Array subfield.S2 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let e ← field.E.basis 4#usize l
    let a ← outer.embed.parts e
    let p0 ← Array.index_usize a 0#usize
    let p1 ← Array.index_usize a 1#usize
    let s ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul rho p1
    let s1 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add p0 s
    let a1 ← Array.update v l s1
    ok (cont (iter1, a1))

/-- [aggregate_verify::outer::embed::{aggregate_verify::outer::embed::Lam}::new]: loop 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.Lam.new_loop
  (iter : core.ops.range.Range Std.Usize) (rho : subfield.S2)
  (v : Array subfield.S2 4#usize) :
  Result (Array subfield.S2 4#usize)
  := do
  loop
    (fun (iter1, v1) => outer.embed.Lam.new_loop.body rho iter1 v1)
    (iter, v)

/-- [aggregate_verify::outer::embed::{aggregate_verify::outer::embed::Lam}::new]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.Lam.new (rho : subfield.S2) : Result outer.embed.Lam := do
  let v := Array.repeat 4#usize subfield.S2.ZERO
  let v1 ←
    outer.embed.Lam.new_loop { start := 0#usize, «end» := 4#usize } rho v
  ok v1

/-- [aggregate_verify::outer::embed::dot]: loop body 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.dot_loop.body
  (a : Slice subfield.S2) (b : Slice subfield.S2)
  (iter : core.ops.range.Range Std.Usize) (s : subfield.Wide2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.Wide2)
    subfield.Wide2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 ← Slice.index_usize a i
    let s2 ← Slice.index_usize b i
    let s3 ← subfield.Wide2.add_mul s s1 s2
    ok (cont (iter1, s3))

/-- [aggregate_verify::outer::embed::dot]: loop 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice subfield.S2)
  (b : Slice subfield.S2) (s : subfield.Wide2) :
  Result subfield.Wide2
  := do
  loop
    (fun (iter1, s1) => outer.embed.dot_loop.body a b iter1 s1)
    (iter, s)

/-- [aggregate_verify::outer::embed::dot]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.dot
  (a : Slice subfield.S2) (b : Slice subfield.S2) : Result subfield.S2 := do
  let s ← subfield.Wide2.zero
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let s1 ← outer.embed.dot_loop { start := 0#usize, «end» := i2 } a b s
  subfield.Wide2.reduce s1

/-- [aggregate_verify::outer::embed::eq]: loop body 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.eq_loop.body
  (a : Slice subfield.S2) (b : Slice subfield.S2)
  (iter : core.ops.range.Range Std.Usize) (s : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 ← Slice.index_usize a i
    let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE s1
    let s3 ← Slice.index_usize b i
    let s4 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s2 s3
    let s5 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s s4
    ok (cont (iter1, s5))

/-- [aggregate_verify::outer::embed::eq]: loop 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.eq_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice subfield.S2)
  (b : Slice subfield.S2) (s : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, s1) => outer.embed.eq_loop.body a b iter1 s1)
    (iter, s)

/-- [aggregate_verify::outer::embed::eq]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.eq
  (a : Slice subfield.S2) (b : Slice subfield.S2) : Result subfield.S2 := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  outer.embed.eq_loop { start := 0#usize, «end» := i2 } a b subfield.S2.ONE

/-- [aggregate_verify::outer::embed::eq_table]: loop body 1:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.eq_table_loop0_loop0.body
  (x : subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice subfield.S2) t
        i
    let high ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s x
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        subfield.S2) t i
    let s2 ← subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign s1 high
    let t1 := index_mut_back s2
    let t2 ← alloc.vec.Vec.push t1 high
    ok (cont (iter1, t2))

/-- [aggregate_verify::outer::embed::eq_table]: loop 1:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.eq_table_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : alloc.vec.Vec subfield.S2)
  (x : subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, t1) => outer.embed.eq_table_loop0_loop0.body x iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::embed::eq_table]: loop body 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.eq_table_loop0.body
  (iter : core.slice.iter.Iter subfield.S2) (t : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.slice.iter.Iter subfield.S2) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done t)
  | some x =>
    let i := alloc.vec.Vec.len t
    let t1 ←
      outer.embed.eq_table_loop0_loop0 { start := 0#usize, «end» := i } t x
    ok (cont (iter1, t1))

/-- [aggregate_verify::outer::embed::eq_table]: loop 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.eq_table_loop0
  (iter : core.slice.iter.Iter subfield.S2) (t : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, t1) => outer.embed.eq_table_loop0.body iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::embed::eq_table]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.eq_table
  (r : Slice subfield.S2) : Result (alloc.vec.Vec subfield.S2) := do
  let i := Slice.len r
  let i1 ← 1#usize <<< i
  let t := alloc.vec.Vec.with_capacity subfield.S2 i1
  let t1 ← alloc.vec.Vec.push t subfield.S2.ONE
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter r
  outer.embed.eq_table_loop0 iter t1

/-- [aggregate_verify::outer::embed::squared]: loop body 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.squared_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ => let v1 ← field.kmul v v
              ok (cont (iter1, v1))

/-- [aggregate_verify::outer::embed::squared]: loop 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.squared_loop
  (iter : core.ops.range.Range Std.Usize) (v : Std.U64) : Result Std.U64 := do
  loop
    (fun (iter1, v1) => outer.embed.squared_loop.body iter1 v1)
    (iter, v)

/-- [aggregate_verify::outer::embed::squared]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.embed.squared (v : Std.U64) (n : Std.Usize) : Result Std.U64 := do
  outer.embed.squared_loop { start := 0#usize, «end» := n } v

/-- [aggregate_verify::outer::embed::inverse]: loop body 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.embed.inverse_loop.body
  (norm : Std.U64) (r : Std.U64) (n : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  if n < 63#usize
  then
    let i ← outer.embed.squared r n
    let i1 ← field.kmul i r
    let i2 ← outer.embed.squared i1 1#usize
    let r1 ← field.kmul i2 norm
    let i3 ← 2#usize * n
    let n1 ← i3 + 1#usize
    ok (cont (r1, n1))
  else ok (done r)

/-- [aggregate_verify::outer::embed::inverse]: loop 0:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.embed.inverse_loop
  (norm : Std.U64) (r : Std.U64) (n : Std.Usize) : Result Std.U64 := do
  loop
    (fun (r1, n1) => outer.embed.inverse_loop.body norm r1 n1)
    (r, n)

/-- [aggregate_verify::outer::embed::inverse]:
    Source: 'aggregate/verify/src/outer/embed.rs' -/
def _root_.aggregate_verify.outer.embed.inverse (z : subfield.S2) : Result subfield.S2 := do
  let i ← Array.index_usize z 0#usize
  let i1 ← Array.index_usize z 1#usize
  let i2 ← field.kmul_x i1
  let i3 ← lift (i ^^^ i2)
  let i4 ← Array.index_usize z 1#usize
  let s ←
    subfield.S2.Insts.CoreOpsArithMulS2S2.mul z (Array.make 2#usize [ i3, i4 ])
  let norm ← Array.index_usize s 0#usize
  let r ← outer.embed.inverse_loop norm norm 1#usize
  let i5 ← field.kmul r r
  subfield.S2.Insts.Aggregate_verifySubfieldFe.mul_k
    (Array.make 2#usize [ i3, i4 ]) i5

end aggregate_verify
