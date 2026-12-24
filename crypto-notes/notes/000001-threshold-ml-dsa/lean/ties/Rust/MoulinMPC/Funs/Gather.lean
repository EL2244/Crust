-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.AllocSrcVecMod
import Rust.MoulinMPC.Funs.Channel
import Rust.MoulinMPC.Funs.Parties
import Rust.MoulinMPC.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::new]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Sum.new
  (vector : moulin_core.pack.Vector) (senders : Std.Usize) :
  Result gather.Sum
  := do
  let v ← wire.summed vector senders
  if v.bits < 64#u32
  then
    let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 vector.count
    ok { narrow := v1, wide := (alloc.vec.Vec.new Std.U128) }
  else
    let v1 ← alloc.vec.from_elem core.clone.CloneU128 0#u128 vector.count
    ok { narrow := (alloc.vec.Vec.new Std.U64), wide := v1 }

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::add]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Sum.add_loop0.body
  (values : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        values i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v i
    let i3 ← i2 + i1
    let v1 := index_mut_back i3
    ok (cont (iter1, v1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::add]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Sum.add_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (values : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, v1) => gather.Sum.add_loop0.body values iter1 v1)
    (iter, v)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::add]: loop body 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Sum.add_loop1.body
  (values : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        values i
    let i2 ← lift (UScalar.cast .U128 i1)
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        v i
    let i4 ← i3 + i2
    let v1 := index_mut_back i4
    ok (cont (iter1, v1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::add]: loop 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Sum.add_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (values : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, v1) => gather.Sum.add_loop1.body values iter1 v1)
    (iter, v)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::add]: loop body 2:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Sum.add_loop2.body
  (i : Std.U64) (values : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        values i1
    let sum ← i2 + i3
    let sum1 ← if sum >= i
               then sum - i
               else ok sum
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i1
    let v1 := index_mut_back sum1
    ok (cont (iter1, v1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::add]: loop 2:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Sum.add_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (i : Std.U64) (values : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => gather.Sum.add_loop2.body i values iter1 v1)
    (iter, v)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::add]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Sum.add
  (self : gather.Sum) (vector : moulin_core.pack.Vector) (bytes : Slice Std.U8)
  :
  Result gather.Sum
  := do
  if vector.bits > 64#u32
  then
    let values ← moulin_core.pack.Vector.read_wide vector bytes
    let i := alloc.vec.Vec.len self.wide
    let v ←
      gather.Sum.add_loop0 { start := 0#usize, «end» := i } self.wide values
    ok { self with wide := v }
  else
    let values ← moulin_core.pack.Vector.read_words vector bytes
    let i := alloc.vec.Vec.len self.wide
    let v ←
      gather.Sum.add_loop1 { start := 0#usize, «end» := i } self.wide values
    let i1 := alloc.vec.Vec.len self.narrow
    let v1 ←
      gather.Sum.add_loop2 { start := 0#usize, «end» := i1 } self.narrow
        vector.modulus values
    ok { narrow := v1, wide := v }

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::write]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Sum.write_loop.body
  (v : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) v i
    let i2 ← lift (UScalar.cast .U64 i1)
    let words1 ← alloc.vec.Vec.push words i2
    ok (cont (iter1, words1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::write]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Sum.write_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U128)
  (words : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => gather.Sum.write_loop.body v iter1 words1)
    (iter, words)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Sum}::write]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Sum.write
  (self : gather.Sum) (form : moulin_core.pack.Vector)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if form.bits < 64#u32
  then
    let s := alloc.vec.Vec.deref self.narrow
    moulin_core.pack.Vector.write_words form out s
  else
    if form.bits > 64#u32
    then
      let s := alloc.vec.Vec.deref self.wide
      moulin_core.pack.Vector.write_wide form out s
    else
      let i := alloc.vec.Vec.len self.wide
      let words := alloc.vec.Vec.with_capacity Std.U64 i
      let i1 := alloc.vec.Vec.len self.wide
      let words1 ←
        gather.Sum.write_loop { start := 0#usize, «end» := i1 } self.wide words
      let s := alloc.vec.Vec.deref words1
      moulin_core.pack.Vector.write_words form out s

/-- [moulin_mpc::gather::is_summed]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.is_summed (field : wire.Field) : Result Bool := do
  let b ←
    wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Summed
  if b
  then ok true
  else
    wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Products

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop body 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.new_loop0_loop0.body
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (summed : alloc.vec.Vec gather.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    gather.Sum)) (alloc.vec.Vec gather.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done summed)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) f.entry k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let i1 ← parties.Parties.size parties1 f1.from
    let s ← gather.Sum.new v i1
    let summed1 ← alloc.vec.Vec.push summed s
    ok (cont (iter1, summed1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field)
  (parties1 : parties.Parties) (i : Std.Usize)
  (summed : alloc.vec.Vec gather.Sum) :
  Result (alloc.vec.Vec gather.Sum)
  := do
  loop
    (fun (iter1, summed1) => gather.Gather.new_loop0_loop0.body fields parties1
      i iter1 summed1)
    (iter, summed)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop body 2:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.new_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (listed : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done listed)
  | some _ =>
    let listed1 ← alloc.vec.Vec.push listed (alloc.vec.Vec.new Std.U8)
    ok (cont (iter1, listed1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop 2:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.new_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (listed : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, listed1) => gather.Gather.new_loop0_loop1.body iter1 listed1)
    (iter, listed)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.new_loop0.body
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties)
  (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (sums : alloc.vec.Vec (alloc.vec.Vec gather.Sum)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec (alloc.vec.Vec
    gather.Sum))) ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec (alloc.vec.Vec gather.Sum))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entries, sums))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let b ← gather.is_summed f
    if b
    then
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          fields i
      let i1 := alloc.vec.Vec.len f1.entry
      let summed ←
        gather.Gather.new_loop0_loop0 { start := 0#usize, «end» := i1 } fields
          parties1 i (alloc.vec.Vec.new gather.Sum)
      let entries1 ←
        alloc.vec.Vec.push entries (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let sums1 ← alloc.vec.Vec.push sums summed
      ok (cont (iter1, entries1, sums1))
    else
      let i1 ← parties.Parties.count parties1
      let listed ←
        gather.Gather.new_loop0_loop1 { start := 0#usize, «end» := i1 }
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let entries1 ← alloc.vec.Vec.push entries listed
      let sums1 ← alloc.vec.Vec.push sums (alloc.vec.Vec.new gather.Sum)
      ok (cont (iter1, entries1, sums1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.new_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field)
  (parties1 : parties.Parties)
  (entries : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (sums : alloc.vec.Vec (alloc.vec.Vec gather.Sum)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec (alloc.vec.Vec gather.Sum)))
  := do
  loop
    (fun (iter1, entries1, sums1) => gather.Gather.new_loop0.body fields
      parties1 iter1 entries1 sums1)
    (iter, entries, sums)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop body 3:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.new_loop1.body
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties)
  (iter : core.ops.range.Range Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done taken)
  | some place =>
    let s := alloc.vec.Vec.deref fields
    let s1 ← wire.senders s
    let b ← parties.Parties.holds parties1 s1 place
    let taken1 ← alloc.vec.Vec.push taken (¬ b)
    ok (cont (iter1, taken1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]: loop 3:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.new_loop1
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field)
  (parties1 : parties.Parties) (taken : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, taken1) => gather.Gather.new_loop1.body fields parties1 iter1
      taken1)
    (iter, taken)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::new]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Gather.new
  (fields : alloc.vec.Vec wire.Field) (parties1 : parties.Parties) :
  Result gather.Gather
  := do
  let i := alloc.vec.Vec.len fields
  let (entries, sums) ←
    gather.Gather.new_loop0 { start := 0#usize, «end» := i } fields parties1
      (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (alloc.vec.Vec.new (alloc.vec.Vec gather.Sum))
  let i1 ← parties.Parties.count parties1
  let taken ←
    gather.Gather.new_loop1 { start := 0#usize, «end» := i1 } fields parties1
      (alloc.vec.Vec.new Bool)
  ok
    {
      fields,
      parties := parties1,
      entries,
      sums,
      taken,
      none := (alloc.vec.Vec.new Std.U64)
    }

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::owing]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.owing_loop.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (owing : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done owing)
  | some place =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v place
    if b
    then ok (cont (iter1, owing))
    else let owing1 ← alloc.vec.Vec.push owing place
         ok (cont (iter1, owing1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::owing]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.owing_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (owing : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, owing1) => gather.Gather.owing_loop.body v iter1 owing1)
    (iter, owing)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::owing]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Gather.owing
  (self : gather.Gather) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.taken
  gather.Gather.owing_loop { start := 0#usize, «end» := i } self.taken
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::add]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.add_loop.body
  (v : alloc.vec.Vec wire.Field) (i : Std.Usize) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec gather.Sum)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec gather.Sum)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    gather.Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let vector ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) f.entry k
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec gather.Sum)) v1 i
    let (s, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        gather.Sum) v2 k
    let i1 ← moulin_core.pack.Vector.len vector
    let i2 ← «at» + i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := «at», «end» := i2 }
    let s2 ← gather.Sum.add s vector s1
    let i3 ← moulin_core.pack.Vector.len vector
    let at1 ← «at» + i3
    let v3 := index_mut_back1 s2
    let v4 := index_mut_back v3
    ok (cont (iter1, v4, at1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::add]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.add_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (v1 : alloc.vec.Vec (alloc.vec.Vec gather.Sum)) (i : Std.Usize)
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec gather.Sum))
  := do
  loop
    (fun (iter1, v2, at1) => gather.Gather.add_loop.body v i bytes iter1 v2
      at1)
    (iter, v1, «at»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::add]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Gather.add
  (self : gather.Gather) (i : Std.Usize) (place : Std.Usize)
  (bytes : Slice Std.U8) :
  Result gather.Gather
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let b ← gather.is_summed f
  if b
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        gather.Sum)) self.sums i
    let i1 := alloc.vec.Vec.len v
    let v1 ←
      gather.Gather.add_loop { start := 0#usize, «end» := i1 } self.fields
        self.sums i bytes 0#usize
    ok { self with sums := v1 }
  else
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec Std.U8))) self.entries i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v1 place
    let v2 := index_mut_back1 v
    let v3 := index_mut_back v2
    ok { self with entries := v3 }

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::take]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.take_loop.body
  (place : Std.Usize) (message : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : gather.Gather)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gather.Gather ×
    Std.Usize) gather.Gather)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        self.fields i
    let v ← wire.Field.sent_in f self.parties place
    let s := alloc.vec.Vec.deref v
    let i1 ← moulin_core.pack.len s
    let «end» ← «at» + i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        self.fields i
    let b ← wire.Field.sends f1 self.parties place
    if b
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := «at», «end» }
      let self1 ← gather.Gather.add self i place s1
      ok (cont (iter1, self1, «end»))
    else ok (cont (iter1, self, «end»))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::take]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.take_loop
  (iter : core.ops.range.Range Std.Usize) (self : gather.Gather)
  (place : Std.Usize) (message : Slice Std.U8) («at» : Std.Usize) :
  Result gather.Gather
  := do
  loop
    (fun (iter1, self1, at1) => gather.Gather.take_loop.body place message
      iter1 self1 at1)
    (iter, self, «at»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::take]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Gather.take
  (self : gather.Gather) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × gather.Gather)
  := do
  let i := alloc.vec.Vec.len self.taken
  if place >= i
  then ok (core.result.Result.Err error.Abort.Message, self)
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.taken place
    if b
    then ok (core.result.Result.Err error.Abort.Message, self)
    else
      let s := alloc.vec.Vec.deref self.fields
      let v ← wire.sent_by s self.parties place
      let s1 := alloc.vec.Vec.deref v
      let b1 ← moulin_core.pack.fits s1 message
      if b1
      then
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            self.taken place
        let i1 := alloc.vec.Vec.len self.fields
        let v1 := index_mut_back true
        let self1 ←
          gather.Gather.take_loop { start := 0#usize, «end» := i1 }
            { self with taken := v1 } place message 0#usize
        ok (core.result.Result.Ok (), self1)
      else ok (core.result.Result.Err error.Abort.Message, self)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::products]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.products_loop.body
  (v : alloc.vec.Vec wire.Field) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let b ←
      wire.Route.Insts.CoreCmpPartialEqRoute.eq f.route wire.Route.Products
    if b
    then
      let i1 := alloc.vec.Vec.len v
      if «at» = i1
      then ok (cont (iter1, i))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::products]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.products_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => gather.Gather.products_loop.body v iter1 at1)
    (iter, «at»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::products]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Gather.products
  (self : gather.Gather) : Result (Slice Std.U64) := do
  let «at» := alloc.vec.Vec.len self.fields
  let i := alloc.vec.Vec.len self.fields
  let at1 ←
    gather.Gather.products_loop { start := 0#usize, «end» := i } self.fields
      «at»
  let i1 := alloc.vec.Vec.len self.fields
  if at1 < i1
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        gather.Sum)) self.sums at1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gather.Sum) v
        0#usize
    ok (alloc.vec.Vec.deref s.narrow)
  else ok (alloc.vec.Vec.deref self.none)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::hand_on]: loop body 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.hand_on_loop0_loop0.body
  (sender : Std.Usize) (entry : alloc.vec.Vec Std.U8) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × Std.Usize) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some receiver =>
    if receiver != sender
    then
      let (v, index_mut_back) ← Slice.index_mut_usize «private» receiver
      let i ← «at» + each
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          entry { start := «at», «end» := i }
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      let at1 ← «at» + each
      let s1 := index_mut_back v1
      ok (cont (iter1, s1, at1))
    else ok (cont (iter1, «private», «at»))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::hand_on]: loop 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.hand_on_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («private» : Slice (alloc.vec.Vec Std.U8)) (sender : Std.Usize)
  (entry : alloc.vec.Vec Std.U8) (each : Std.Usize) («at» : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1, at1) => gather.Gather.hand_on_loop0_loop0.body
      sender entry each iter1 private1 at1)
    (iter, «private», «at»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::hand_on]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.hand_on_loop0.body
  (v : alloc.vec.Vec wire.Field) (p : parties.Parties) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec Std.U8) × (Slice
    (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) × (alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, common, «private»))
  | some sender =>
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec Std.U8))) v1 i
    let (v3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v2 sender
    let (entry, v4) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v3
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let s ← wire.Field.entry_of f p sender
    let length ← moulin_core.pack.len s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let b ← wire.Field.lists f1
    let (v5, listed) ←
      if b
      then
        let v6 := index_mut_back1 v4
        let v7 := index_mut_back v6
        ok (v7, length)
      else
        let v6 := index_mut_back1 v4
        let v7 := index_mut_back v6
        ok (v7, 0#usize)
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let each ←
      match f2.route with
      | wire.Route.Listed => ok 0#usize
      | wire.Route.Summed => ok 0#usize
      | wire.Route.Echo _ => ok wire.TAG
      | wire.Route.Handed => ok length
      | wire.Route.Products => ok 0#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        entry { «end» := listed }
    let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s1
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) v
        i
    let iter2 ← parties.Parties.places p f3.to
    let private1 ←
      gather.Gather.hand_on_loop0_loop0 iter2 «private» sender entry each
        listed
    ok (cont (iter1, v5, common1, private1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::hand_on]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.hand_on_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec wire.Field)
  (p : parties.Parties)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (i : Std.Usize)
  (common : alloc.vec.Vec Std.U8) («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v2, common1, private1) => gather.Gather.hand_on_loop0.body v p
      i iter1 v2 common1 private1)
    (iter, v1, common, «private»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::hand_on]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Gather.hand_on
  (self : gather.Gather) (i : Std.Usize) (common : alloc.vec.Vec Std.U8)
  («private» : Slice (alloc.vec.Vec Std.U8)) :
  Result (gather.Gather × (alloc.vec.Vec Std.U8) × (Slice (alloc.vec.Vec
    Std.U8)))
  := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      self.fields i
  let iter ← parties.Parties.places self.parties f.from
  let (v, common1, private1) ←
    gather.Gather.hand_on_loop0 iter self.fields self.parties self.entries i
      common «private»
  ok ({ self with entries := v }, common1, private1)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop body 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.close_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some _ =>
    let private1 ← alloc.vec.Vec.push «private» (alloc.vec.Vec.new Std.U8)
    ok (cont (iter1, private1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop 0:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.close_loop0
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => gather.Gather.close_loop0.body iter1 private1)
    (iter, «private»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop body 2:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.close_loop1_loop0.body
  (handed : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «private»)
  | some place =>
    let i ← place - 1#usize
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) «private» i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) handed place
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    let private1 := index_mut_back v3
    ok (cont (iter1, private1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop 2:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.close_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (handed : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, private1) => gather.Gather.close_loop1_loop0.body handed iter1
      private1)
    (iter, «private»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop body 3:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.close_loop1_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec gather.Sum)) (i : Std.Usize)
  (forms : alloc.vec.Vec moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize) (common : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done common)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        gather.Sum)) v i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gather.Sum) v1
        k
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) forms k
    let common1 ← gather.Sum.write s v2 common
    ok (cont (iter1, common1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop 3:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.close_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec gather.Sum))
  (common : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (forms : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, common1) => gather.Gather.close_loop1_loop1.body v i forms
      iter1 common1)
    (iter, common)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop body 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gather.Gather.close_loop1.body
  (handed : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (self : gather.Gather)
  (common : alloc.vec.Vec Std.U8)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gather.Gather ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (gather.Gather × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, common, «private»))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        self.fields i
    let b ←
      wire.Route.Insts.CoreCmpPartialEqRoute.eq f.route wire.Route.Products
    if b
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec moulin_core.field.Fp)) handed 0#usize
      let s := alloc.vec.Vec.deref v
      let v1 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
      let s1 := alloc.vec.Vec.deref v1
      let common1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s1
      let i1 := alloc.vec.Vec.len handed
      let private1 ←
        gather.Gather.close_loop1_loop0 { start := 1#usize, «end» := i1 }
          handed «private»
      ok (cont (iter1, self, common1, private1))
    else
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          self.fields i
      let b1 ←
        wire.Route.Insts.CoreCmpPartialEqRoute.eq f1.route wire.Route.Summed
      if b1
      then
        let f2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            wire.Field) self.fields i
        let forms ← wire.Field.common_in f2 self.parties
        let i1 := alloc.vec.Vec.len forms
        let common1 ←
          gather.Gather.close_loop1_loop1 { start := 0#usize, «end» := i1 }
            self.sums common i forms
        ok (cont (iter1, self, common1, «private»))
      else
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «private»)
        let (self1, common1, s1) ← gather.Gather.hand_on self i common s
        let private1 := deref_mut_back s1
        ok (cont (iter1, self1, common1, private1))

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]: loop 1:
    Source: 'moulin/mpc/src/gather.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gather.Gather.close_loop1
  (iter : core.ops.range.Range Std.Usize) (self : gather.Gather)
  (handed : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (common : alloc.vec.Vec Std.U8)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (gather.Gather × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, self1, common1, private1) => gather.Gather.close_loop1.body
      handed iter1 self1 common1 private1)
    (iter, self, common, «private»)

/-- [moulin_mpc::gather::{moulin_mpc::gather::Gather}::close]:
    Source: 'moulin/mpc/src/gather.rs' -/
def _root_.moulin_mpc.gather.Gather.close
  (self : gather.Gather)
  (handed : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (channel.Landed × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i ← parties.Parties.count self.parties
  let «private» ←
    gather.Gather.close_loop0 { start := 0#usize, «end» := i }
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  let i1 := alloc.vec.Vec.len self.fields
  let (self1, common, private1) ←
    gather.Gather.close_loop1 { start := 0#usize, «end» := i1 } self handed
      (alloc.vec.Vec.new Std.U8) «private»
  let l ← channel.Landed.whole self1.fields self1.parties common
  ok (l, private1)

end moulin_mpc
