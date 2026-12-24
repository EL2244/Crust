-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.Link
import Rust.FlatVerifyRegistered.Funs.LinkPlain
import Rust.FlatVerifyRegistered.Funs.LinkTree
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.RegisteredTree
import Rust.FlatVerifyRegistered.Funs.Rounds
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::powers::BLOCKS]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.BLOCKS : Std.Usize := 4#usize

/-- [aggregate_flat_verify_registered::registered::powers::weighed]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.weighed_loop.body
  (blocks : Array e.E 4#usize) (bits : Slice e.E)
  (sums : Slice (alloc.vec.Vec e.E)) (iter : core.ops.range.Range Std.Usize)
  (total : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some b =>
    let v ← Slice.index_usize sums b
    let s := alloc.vec.Vec.deref v
    let e1 ← e.plain.dot bits s
    let e2 ← Array.index_usize blocks b
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let total1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign total e3
    ok (cont (iter1, total1))

/-- [aggregate_flat_verify_registered::registered::powers::weighed]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (blocks : Array e.E 4#usize)
  (bits : Slice e.E) (sums : Slice (alloc.vec.Vec e.E)) (total : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, total1) => registered.powers.weighed_loop.body blocks bits
      sums iter1 total1)
    (iter, total)

/-- [aggregate_flat_verify_registered::registered::powers::weighed]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.powers.weighed
  (blocks : Array e.E 4#usize) (bits : Slice e.E)
  (sums : Slice (alloc.vec.Vec e.E)) :
  Result e.E
  := do
  registered.powers.weighed_loop
    { start := 0#usize, «end» := registered.powers.BLOCKS } blocks bits sums
    e.E.ZERO

/-- [aggregate_flat_verify_registered::registered::powers::DIGEST_AT]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.DIGEST_AT : Result Std.Usize :=
  fq.DEGREE * registered.RING_BITS

/-- [aggregate_flat_verify_registered::registered::powers::DIGIT_BITS]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.DIGIT_BITS : Std.Usize := 14#usize

/-- [aggregate_flat_verify_registered::registered::powers::DIGITS]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.DIGITS : Result Std.Usize := do
  let i ← registered.DIGEST_BITS
  core.num.Usize.div_ceil i registered.powers.DIGIT_BITS

/-- [aggregate_flat_verify_registered::registered::powers::base]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.base
  (g : Std.Usize) : Result registered.powers.Base := do
  if g < fq.DEGREE
  then
    let i ← registered.RING_BITS * g
    ok
      {
        block := 0#usize,
        field := g,
        first := 0#usize,
        degree := fq.DEGREE,
        width := registered.RING_BITS,
        «at» := i,
        bits := registered.RING_BITS
      }
  else
    let i ← g - fq.DEGREE
    let i1 ← registered.powers.DIGITS
    let field ← i / i1
    let i2 ← g - fq.DEGREE
    let i3 ← registered.powers.DIGITS
    let digit ← i2 % i3
    let i4 ← registered.powers.DIGIT_BITS * digit
    let i5 ← registered.DIGEST_BITS
    let bits ← i5 - i4
    let i6 ← 1#usize + digit
    let i7 ← registered.DIGEST_BITS
    let i8 ← i7 * field
    let i9 ← registered.powers.DIGEST_AT
    let i10 ← i9 + i8
    let i11 ← registered.powers.DIGIT_BITS * digit
    let i12 ← i10 + i11
    if bits < registered.powers.DIGIT_BITS
    then
      let i13 ← registered.DIGEST_BITS
      ok
        {
          block := i6,
          field,
          first := fq.DEGREE,
          degree := fp.DEGREE,
          width := i13,
          «at» := i12,
          bits
        }
    else
      let i13 ← registered.DIGEST_BITS
      ok
        {
          block := i6,
          field,
          first := fq.DEGREE,
          degree := fp.DEGREE,
          width := i13,
          «at» := i12,
          bits := registered.powers.DIGIT_BITS
        }

/-- [aggregate_flat_verify_registered::registered::powers::BASES]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.BASES : Result Std.Usize := do
  let i ← registered.powers.DIGITS
  let i1 ← fp.DEGREE * i
  fq.DEGREE + i1

/-- [aggregate_flat_verify_registered::registered::powers::block_weights]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.block_weights_loop.body
  (bases : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (blocks : Array e.E 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array e.E 4#usize))
    (Array e.E 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some g =>
    let b ← registered.powers.base g
    let (e1, index_mut_back) ← Array.index_mut_usize blocks b.block
    let e2 ← Slice.index_usize bases g
    let e3 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign e1 e2
    let a := index_mut_back e3
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::registered::powers::block_weights]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.block_weights_loop
  (iter : core.ops.range.Range Std.Usize) (bases : Slice e.E)
  (blocks : Array e.E 4#usize) :
  Result (Array e.E 4#usize)
  := do
  loop
    (fun (iter1, blocks1) => registered.powers.block_weights_loop.body bases
      iter1 blocks1)
    (iter, blocks)

/-- [aggregate_flat_verify_registered::registered::powers::block_weights]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.block_weights
  (bases : Slice e.E) : Result (Array e.E 4#usize) := do
  let blocks := Array.repeat 4#usize e.E.ZERO
  let i ← registered.powers.BASES
  registered.powers.block_weights_loop { start := 0#usize, «end» := i } bases
    blocks

/-- [aggregate_flat_verify_registered::registered::powers::LOG_BLOCK_WORDS]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.LOG_BLOCK_WORDS : Std.Usize := 2#usize

/-- [aggregate_flat_verify_registered::registered::powers::LOG_BLOCK_BITS]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.LOG_BLOCK_BITS : Result Std.Usize :=
  registered.powers.LOG_BLOCK_WORDS + 6#usize

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_at_bits]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_at_bits_loop.body
  («at» : Std.Usize) (value : Std.U64) (w : e.E)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice e.E)) (Slice
    e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a =>
    let i ← value >>> a
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let i2 ← «at» + a
      let (e1, index_mut_back) ← Slice.index_mut_usize sums i2
      let e2 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign e1 w
      let s := index_mut_back e2
      ok (cont (iter1, s))
    else ok (cont (iter1, sums))

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_at_bits]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_at_bits_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice e.E) («at» : Std.Usize)
  (value : Std.U64) (w : e.E) :
  Result (Slice e.E)
  := do
  loop
    (fun (iter1, sums1) => registered.powers.plain.add_at_bits_loop.body «at»
      value w iter1 sums1)
    (iter, sums)

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_at_bits]:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_at_bits
  (sums : Slice e.E) («at» : Std.Usize) (value : Std.U64) (bits : Std.Usize)
  (w : e.E) :
  Result (Slice e.E)
  := do
  registered.powers.plain.add_at_bits_loop { start := 0#usize, «end» := bits }
    sums «at» value w

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_digest]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_digest_loop.body
  (w : e.E) (iter : core.ops.range.Range Std.Usize) (sums : Slice e.E)
  (f : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice e.E) × fp.Fp)
    (Slice e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some t =>
    let i ← registered.DIGEST_BITS
    let i1 ← i * t
    let i2 ← Array.index_usize f t
    let i3 ← registered.DIGEST_BITS
    let sums1 ← registered.powers.plain.add_at_bits sums i1 i2 i3 w
    ok (cont (iter1, sums1, f))

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_digest]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_digest_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice e.E) (f : fp.Fp)
  (w : e.E) :
  Result (Slice e.E)
  := do
  loop
    (fun (iter1, sums1, f1) => registered.powers.plain.add_digest_loop.body w
      iter1 sums1 f1)
    (iter, sums, f)

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_digest]:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_digest
  (sums : Slice e.E) (f : fp.Fp) (w : e.E) : Result (Slice e.E) := do
  registered.powers.plain.add_digest_loop
    { start := 0#usize, «end» := fp.DEGREE } sums f w

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_ring]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_ring_loop.body
  (w : e.E) (iter : core.ops.range.Range Std.Usize) (sums : Slice e.E)
  (f : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice e.E) × fq.F)
    (Slice e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some t =>
    let i ← registered.RING_BITS * t
    let i1 ← Array.index_usize f t
    let i2 ← lift (UScalar.cast .U64 i1)
    let sums1 ←
      registered.powers.plain.add_at_bits sums i i2 registered.RING_BITS w
    ok (cont (iter1, sums1, f))

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_ring]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_ring_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice e.E) (f : fq.F)
  (w : e.E) :
  Result (Slice e.E)
  := do
  loop
    (fun (iter1, sums1, f1) => registered.powers.plain.add_ring_loop.body w
      iter1 sums1 f1)
    (iter, sums, f)

/-- [aggregate_flat_verify_registered::registered::powers::plain::add_ring]:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.add_ring
  (sums : Slice e.E) (f : fq.F) (w : e.E) : Result (Slice e.E) := do
  registered.powers.plain.add_ring_loop
    { start := 0#usize, «end» := fq.DEGREE } sums f w

/-- [aggregate_flat_verify_registered::registered::powers::plain::block_sums]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.block_sums_loop.body
  (b : Std.Usize) (weights1 : Slice e.E) (ring : Slice fq.F)
  (digest : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    if b = 0#usize
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
      let f ← Slice.index_usize ring x
      let e1 ← Slice.index_usize weights1 x
      let s1 ← registered.powers.plain.add_ring s f e1
      let sums1 := deref_mut_back s1
      ok (cont (iter1, sums1))
    else
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
      let f ← Slice.index_usize digest x
      let i ← b - 1#usize
      let i1 ← registered.powers.DIGIT_BITS * i
      let i2 ← 1#u64 <<< i1
      let f1 ← fp.Fp.scale f i2
      let e1 ← Slice.index_usize weights1 x
      let s1 ← registered.powers.plain.add_digest s f1 e1
      let sums1 := deref_mut_back s1
      ok (cont (iter1, sums1))

/-- [aggregate_flat_verify_registered::registered::powers::plain::block_sums]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.block_sums_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (weights1 : Slice e.E) (ring : Slice fq.F) (digest : Slice fp.Fp)
  (sums : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, sums1) => registered.powers.plain.block_sums_loop.body b
      weights1 ring digest iter1 sums1)
    (iter, sums)

/-- [aggregate_flat_verify_registered::registered::powers::plain::block_sums]:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.plain.block_sums
  (b : Std.Usize) (weights1 : Slice e.E) (ring : Slice fq.F)
  (digest : Slice fp.Fp) :
  Result (alloc.vec.Vec e.E)
  := do
  let i ← registered.powers.LOG_BLOCK_BITS
  let i1 ← 1#usize <<< i
  let sums ← alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO i1
  let i2 := Slice.len weights1
  registered.powers.plain.block_sums_loop { start := 0#usize, «end» := i2 } b
    weights1 ring digest sums

/-- [aggregate_flat_verify_registered::registered::powers::plain::part_sums]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.part_sums_loop.body
  (weights1 : alloc.vec.Vec e.E) (ring : alloc.vec.Vec fq.F)
  (digest : alloc.vec.Vec fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec e.E)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec e.E))) (alloc.vec.Vec (alloc.vec.Vec e.E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some b =>
    let s := alloc.vec.Vec.deref weights1
    let s1 := alloc.vec.Vec.deref ring
    let s2 := alloc.vec.Vec.deref digest
    let v ← registered.powers.plain.block_sums b s s1 s2
    let all1 ← alloc.vec.Vec.push all v
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::registered::powers::plain::part_sums]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.plain.part_sums_loop
  (iter : core.ops.range.Range Std.Usize) (weights1 : alloc.vec.Vec e.E)
  (ring : alloc.vec.Vec fq.F) (digest : alloc.vec.Vec fp.Fp)
  (all : alloc.vec.Vec (alloc.vec.Vec e.E)) :
  Result (alloc.vec.Vec (alloc.vec.Vec e.E))
  := do
  loop
    (fun (iter1, all1) => registered.powers.plain.part_sums_loop.body weights1
      ring digest iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::registered::powers::plain::part_sums]:
    Source: 'aggregate/flat-verify/src/registered/powers/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.plain.part_sums
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0) (place : Slice e.E)
  (ring : Slice fq.F) (digest : Slice fp.Fp) (weight : (fq.F × fp.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec e.E))
  := do
  let weights1 ← e.eq_table place
  let (f, f1) := weight
  let ring1 ← fq.eq_table_scaled ring f
  let digest1 ← fp.eq_table_scaled digest f1
  registered.powers.plain.part_sums_loop
    { start := 0#usize, «end» := registered.powers.BLOCKS } weights1 ring1
    digest1 (alloc.vec.Vec.new (alloc.vec.Vec e.E))

/-- [aggregate_flat_verify_registered::registered::powers::bit_sum]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.bit_sum
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0)
  (tree1 : registered.link.Tree) (c : link.tree.Bits) (ring : Slice fq.F)
  (digest : Slice fp.Fp) (weights1 : registered.rounds.Weights) :
  Result e.E
  := do
  let e1 ← registered.link.Tree.log_places tree1
  let hx ← registered.link.Tree.log_nodes tree1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice e.E)
      c.word { start := registered.powers.LOG_BLOCK_WORDS }
  let v ← e.eq_table s
  let s1 := alloc.vec.Vec.deref v
  let blocks ← registered.powers.block_weights s1
  let s2 := alloc.vec.Vec.deref c.bit
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      c.word { «end» := registered.powers.LOG_BLOCK_WORDS }
  let v1 ← joined e.E.Insts.CoreMarkerCopy s2 s3
  let s4 := alloc.vec.Vec.deref v1
  let bits ← e.eq_table s4
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      c.row { «end» := e1 }
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      fq.F) ring { «end» := e1 }
  let s7 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      fp.Fp) digest { «end» := e1 }
  let entries ←
    registered.powers.plain.part_sums runRunnerInst run1 s5 s6 s7
      weights1.entries
  let s8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      c.row { «end» := hx }
  let s9 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      fq.F) ring { start := registered.link.LOG_NODE_ENTRIES, «end» := e1 }
  let s10 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      fp.Fp) digest { start := registered.link.LOG_NODE_ENTRIES, «end» := e1 }
  let records ←
    registered.powers.plain.part_sums runRunnerInst run1 s8 s9 s10
      weights1.records
  let e2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) c.row e1
  let s11 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice e.E) 
      c.row { start := hx, «end» := e1 }
  let e3 ← e.eq_at s11 0#usize
  let record ← e.E.Insts.CoreOpsArithMulEE.mul e2 e3
  let e4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) c.row e1
  let e5 ← e.E.plus_one e4
  let s12 := alloc.vec.Vec.deref bits
  let s13 := alloc.vec.Vec.deref entries
  let e6 ← registered.powers.weighed blocks s12 s13
  let e7 ← e.E.Insts.CoreOpsArithMulEE.mul e5 e6
  let s14 := alloc.vec.Vec.deref bits
  let s15 := alloc.vec.Vec.deref records
  let e8 ← registered.powers.weighed blocks s14 s15
  let e9 ← e.E.Insts.CoreOpsArithMulEE.mul record e8
  e.E.Insts.CoreOpsArithAddEE.add e7 e9

/-- [aggregate_flat_verify_registered::registered::powers::generator]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.generator
  (g : Std.Usize) (u : Std.Usize) : Result (Std.Usize × Bool) := do
  let b ← registered.powers.base g
  let i ← u + b.field
  if i < b.degree
  then let i1 ← b.first + u
       let i2 ← i1 + b.field
       ok (i2, false)
  else
    let i1 ← b.first + u
    let i2 ← i1 + b.field
    let i3 ← i2 - b.degree
    ok (i3, true)

/-- [aggregate_flat_verify_registered::registered::powers::base_leaves]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.base_leaves_loop.body
  (g : Std.Usize) (low : Slice e.E) (raised : Slice (alloc.vec.Vec e.E))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let (s, twice) ← registered.powers.generator g u
    let «at» ← i * u
    let «from» ← lift (UScalar.cast_fromBool .Usize twice)
    let i1 ← «at» + i
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        e.E) low { start := «at», «end» := i1 }
    let v ← Slice.index_usize raised s
    let i2 ← «from» + i
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice e.E) v
        { start := «from», «end» := i2 }
    let e1 ← e.plain.dot s1 s2
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::powers::base_leaves]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.base_leaves_loop
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize) (low : Slice e.E)
  (raised : Slice (alloc.vec.Vec e.E)) (i : Std.Usize) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => registered.powers.base_leaves_loop.body g low raised
      i iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::powers::base_leaves]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.base_leaves
  (g : Std.Usize) (low : Slice e.E) (raised : Slice (alloc.vec.Vec e.E)) :
  Result e.E
  := do
  let b ← registered.powers.base g
  registered.powers.base_leaves_loop { start := 0#usize, «end» := b.degree } g
    low raised b.width e.E.ZERO

/-- [aggregate_flat_verify_registered::registered::powers::raised]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.raised_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E)
  (power : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    e.E) (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let e1 ← e.E.plus_one power
    let out1 ← alloc.vec.Vec.push out e1
    let power1 ← e.E.sq power
    ok (cont (iter1, out1, power1))

/-- [aggregate_flat_verify_registered::registered::powers::raised]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.raised_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E)
  (power : e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1, power1) => registered.powers.raised_loop.body iter1 out1
      power1)
    (iter, out, power)

/-- [aggregate_flat_verify_registered::registered::powers::raised]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.raised (x : e.E) : Result (alloc.vec.Vec e.E) := do
  let i ← registered.DIGEST_BITS
  let i1 ← i + 1#usize
  registered.powers.raised_loop { start := 0#usize, «end» := i1 }
    (alloc.vec.Vec.new e.E) x

/-- [aggregate_flat_verify_registered::registered::powers::raised_each]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.raised_each_loop.body
  (eta : Array e.E 14#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec e.E)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec e.E))) (alloc.vec.Vec (alloc.vec.Vec e.E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let e1 ← Array.index_usize eta t
    let v ← registered.powers.raised e1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::registered::powers::raised_each]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.raised_each_loop
  (iter : core.ops.range.Range Std.Usize) (eta : Array e.E 14#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec e.E)) :
  Result (alloc.vec.Vec (alloc.vec.Vec e.E))
  := do
  loop
    (fun (iter1, out1) => registered.powers.raised_each_loop.body eta iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::registered::powers::raised_each]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.raised_each
  (eta : Array e.E 14#usize) : Result (alloc.vec.Vec (alloc.vec.Vec e.E)) := do
  let i ← link.ROW_WORDS
  registered.powers.raised_each_loop { start := 0#usize, «end» := i } eta
    (alloc.vec.Vec.new (alloc.vec.Vec e.E))

/-- [aggregate_flat_verify_registered::registered::powers::leaf_table]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.leaf_table_loop.body
  (low : alloc.vec.Vec e.E) (high : alloc.vec.Vec e.E)
  (raised : alloc.vec.Vec (alloc.vec.Vec e.E))
  (iter : core.ops.range.Range Std.Usize) (total : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some g =>
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) high g
    let s := alloc.vec.Vec.deref low
    let s1 := alloc.vec.Vec.deref raised
    let e2 ← registered.powers.base_leaves g s s1
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let total1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign total e3
    ok (cont (iter1, total1))

/-- [aggregate_flat_verify_registered::registered::powers::leaf_table]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.leaf_table_loop
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec e.E)
  (high : alloc.vec.Vec e.E) (raised : alloc.vec.Vec (alloc.vec.Vec e.E))
  (total : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, total1) => registered.powers.leaf_table_loop.body low high
      raised iter1 total1)
    (iter, total)

/-- [aggregate_flat_verify_registered::registered::powers::leaf_table]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.leaf_table
  (eta : Array e.E 14#usize) (point : Slice e.E) : Result e.E := do
  let i ← registered.powers.LOG_BLOCK_BITS
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) point { «end» := i }
  let low ← e.eq_table s
  let i1 ← registered.powers.LOG_BLOCK_BITS
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) point
      { start := i1 }
  let high ← e.eq_table s1
  let raised ← registered.powers.raised_each eta
  let total ← e.E.ONE
  let i2 ← registered.powers.BASES
  registered.powers.leaf_table_loop { start := 0#usize, «end» := i2 } low high
    raised total

/-- [aggregate_flat_verify_registered::registered::powers::bit]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.bit
  (g : Std.Usize) (a : Std.Usize) : Result (Option Std.Usize) := do
  let b ← registered.powers.base g
  if a < b.bits
  then let i ← b.at + a
       ok (some i)
  else ok none

/-- [aggregate_flat_verify_registered::registered::powers::at_power]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.at_power_loop.body
  (bases : Slice e.E) (bits : Slice e.E) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some g =>
    let o1 ← registered.powers.bit g a
    match o1 with
    | none => ok (cont (iter1, sum))
    | some k =>
      let e1 ← Slice.index_usize bases g
      let e2 ← Slice.index_usize bits k
      let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
      let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e3
      ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::powers::at_power]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.at_power_loop
  (iter : core.ops.range.Range Std.Usize) (bases : Slice e.E)
  (bits : Slice e.E) (a : Std.Usize) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => registered.powers.at_power_loop.body bases bits a
      iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::powers::at_power]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.at_power
  (bases : Slice e.E) (bits : Slice e.E) (a : Std.Usize) : Result e.E := do
  let i ← registered.powers.BASES
  registered.powers.at_power_loop { start := 0#usize, «end» := i } bases bits a
    e.E.ZERO

/-- [aggregate_flat_verify_registered::registered::powers::twist_term]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.twist_term
  (tree1 : registered.link.Tree) (p : registered.powers.Points)
  (bits : ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E))) (x : Slice e.E)
  («at» : Slice e.E) (a : Std.Usize) :
  Result e.E
  := do
  let e1 ← registered.link.Tree.log_places tree1
  let hx ← registered.link.Tree.log_nodes tree1
  let bases ← e.eq_table «at»
  let e2 ← Slice.index_usize x e1
  let e3 ← e.E.plus_one e2
  let s := alloc.vec.Vec.deref bases
  let (v, v1) := bits
  let s1 := alloc.vec.Vec.deref v
  let e4 ← registered.powers.at_power s s1 a
  let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e3 e4
  let s2 := alloc.vec.Vec.deref p.entries
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) x { «end» := e1 }
  let e6 ← e.eq_eval s2 s3
  let entries ← e.E.Insts.CoreOpsArithMulEE.mul e5 e6
  let e7 ← Slice.index_usize x e1
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) x { start := hx, «end» := e1 }
  let e8 ← e.eq_at s4 0#usize
  let e9 ← e.E.Insts.CoreOpsArithMulEE.mul e7 e8
  let record ← e.E.Insts.CoreOpsArithMulEE.mul e9 p.last
  let s5 := alloc.vec.Vec.deref bases
  let s6 := alloc.vec.Vec.deref v1
  let e10 ← registered.powers.at_power s5 s6 a
  let e11 ← e.E.Insts.CoreOpsArithMulEE.mul record e10
  let s7 := alloc.vec.Vec.deref p.records
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) x { «end» := hx }
  let e12 ← e.eq_eval s7 s8
  let e13 ← e.E.Insts.CoreOpsArithMulEE.mul e11 e12
  e.E.Insts.CoreOpsArithAddEE.add entries e13

/-- [aggregate_flat_verify_registered::registered::powers::square_each]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.square_each_loop.body
  (iter : core.ops.range.Range Std.Usize) (point : Slice e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice e.E)) (Slice
    e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some k =>
    let e1 ← Slice.index_usize point k
    let e2 ← e.E.sq e1
    let s ← Slice.update point k e2
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_registered::registered::powers::square_each]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.square_each_loop
  (iter : core.ops.range.Range Std.Usize) (point : Slice e.E) :
  Result (Slice e.E)
  := do
  loop
    (fun (iter1, point1) => registered.powers.square_each_loop.body iter1
      point1)
    (iter, point)

/-- [aggregate_flat_verify_registered::registered::powers::square_each]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.square_each
  (point : Slice e.E) : Result (Slice e.E) := do
  let i := Slice.len point
  registered.powers.square_each_loop { start := 0#usize, «end» := i } point

/-- [aggregate_flat_verify_registered::registered::powers::{aggregate_flat_verify_registered::registered::powers::Points}::new]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.Points.new
  (tree1 : registered.link.Tree) (point : Slice e.E) :
  Result registered.powers.Points
  := do
  let i ← registered.link.Tree.log_nodes tree1
  let i1 ← 14#usize + i
  let node ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) point { start := 14#usize, «end» := i1 }
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) point { «end» := 6#usize }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) point { start := 10#usize, «end» := 13#usize }
  let v ← joined e.E.Insts.CoreMarkerCopy s s1
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) point { start := 6#usize, «end» := 10#usize }
  let v1 ← joined e.E.Insts.CoreMarkerCopy s2 node
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) point { «end» := 10#usize }
  let v2 ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s3
  let v3 ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone node
  let e1 ← Slice.index_usize point 10#usize
  let e2 ← Slice.index_usize point 11#usize
  let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
  let e4 ← Slice.index_usize point 12#usize
  let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e3 e4
  ok
    {
      entry_bits := v,
      entries := v1,
      record_bits := v2,
      records := v3,
      last := e5
    }

/-- [aggregate_flat_verify_registered::registered::powers::POWERS]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.POWERS : Std.Usize := registered.RING_BITS

/-- [aggregate_flat_verify_registered::registered::powers::twist_weight]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.twist_weight_loop.body
  (tree1 : registered.link.Tree) (v : alloc.vec.Vec e.E)
  (v1 : alloc.vec.Vec e.E) (v2 : alloc.vec.Vec e.E) (v3 : alloc.vec.Vec e.E)
  (e1 : e.E) (v4 : alloc.vec.Vec e.E) (v5 : alloc.vec.Vec e.E)
  (iter : core.ops.range.Range Std.Usize) (lt : e.E) (x : alloc.vec.Vec e.E)
  («at» : alloc.vec.Vec e.E) (total : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E × (alloc.vec.Vec
    e.E) × (alloc.vec.Vec e.E) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some a =>
    let e2 ← e.E.sq total
    let i ← lift (UScalar.cast .U64 a)
    let e3 ← e.E.pow lt i
    let s := alloc.vec.Vec.deref x
    let s1 := alloc.vec.Vec.deref «at»
    let e4 ←
      registered.powers.twist_term tree1
        {
          entry_bits := v,
          entries := v1,
          record_bits := v2,
          records := v3,
          last := e1
        } (v4, v5) s s1 a
    let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e3 e4
    let total1 ← e.E.Insts.CoreOpsArithAddEE.add e2 e5
    let lt1 ← e.E.sq lt
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s3 ← registered.powers.square_each s2
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut «at»)
    let s5 ← registered.powers.square_each s4
    let at1 := deref_mut_back1 s5
    let x1 := deref_mut_back s3
    ok (cont (iter1, lt1, x1, at1, total1))

/-- [aggregate_flat_verify_registered::registered::powers::twist_weight]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.twist_weight_loop
  (iter : core.ops.range.Range Std.Usize) (tree1 : registered.link.Tree)
  (v : alloc.vec.Vec e.E) (v1 : alloc.vec.Vec e.E) (v2 : alloc.vec.Vec e.E)
  (v3 : alloc.vec.Vec e.E) (e1 : e.E) (v4 : alloc.vec.Vec e.E)
  (v5 : alloc.vec.Vec e.E) (lt : e.E) (x : alloc.vec.Vec e.E)
  («at» : alloc.vec.Vec e.E) (total : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, lt1, x1, at1, total1) =>
      registered.powers.twist_weight_loop.body tree1 v v1 v2 v3 e1 v4 v5 iter1
      lt1 x1 at1 total1)
    (iter, lt, x, «at», total)

/-- [aggregate_flat_verify_registered::registered::powers::twist_weight]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.twist_weight
  (tree1 : registered.link.Tree) (point : Slice e.E) (place : Slice e.E)
  (base : Slice e.E) (batch : e.E) :
  Result e.E
  := do
  let p ← registered.powers.Points.new tree1 point
  let s := alloc.vec.Vec.deref p.entry_bits
  let v ← e.eq_table s
  let s1 := alloc.vec.Vec.deref p.record_bits
  let v1 ← e.eq_table s1
  let x ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone place
  let «at» ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone base
  let total ←
    registered.powers.twist_weight_loop
      { start := 0#usize, «end» := registered.powers.POWERS } tree1
      p.entry_bits p.entries p.record_bits p.records p.last v v1 batch x «at»
      e.E.ZERO
  let i ← registered.powers.POWERS - 1#usize
  let i1 ← e.E.BITS
  let i2 ← i1 - i
  e.E.frob total i2

/-- [aggregate_flat_verify_registered::registered::powers::frobenius_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.frobenius_sum_loop.body
  (ya : Array e.E 23#usize) (iter : core.ops.range.Range Std.Usize) (sum : e.E)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let e1 ← e.E.sq sum
    let i ← registered.powers.POWERS - 1#usize
    let i1 ← i - j
    let e2 ← Array.index_usize ya i1
    let sum1 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::powers::frobenius_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.frobenius_sum_loop
  (iter : core.ops.range.Range Std.Usize) (ya : Array e.E 23#usize) (sum : e.E)
  :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => registered.powers.frobenius_sum_loop.body ya iter1
      sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::powers::frobenius_sum]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.powers.frobenius_sum
  (ya : Array e.E 23#usize) : Result e.E := do
  registered.powers.frobenius_sum_loop
    { start := 0#usize, «end» := registered.powers.POWERS } ya e.E.ZERO

/-- [aggregate_flat_verify_registered::registered::powers::side_one]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.side_one
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0)
  (tree1 : registered.link.Tree) (rounds1 : registered.powers.Rounds)
  (point : Slice e.E) (eta : Array e.E 14#usize) (ring : Slice fq.F)
  (digest : Slice fp.Fp) (weights1 : registered.rounds.Weights) :
  Result (core.result.Result e.E Refusal)
  := do
  let s := alloc.vec.Vec.deref rounds1.place
  let s1 := alloc.vec.Vec.deref rounds1.base
  let weight ← registered.powers.twist_weight tree1 point s s1 rounds1.batch
  let e1 ← e.E.plus_one rounds1.value
  let e2 ← e.E.Insts.CoreOpsArithMulEE.mul weight e1
  let r ← need_equal rounds1.twisted e2 check.Check.TwistEnd
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let bits ←
      registered.powers.bit_sum runRunnerInst run1 tree1 rounds1.bits ring
        digest weights1
    let r1 ← need_equal rounds1.bits.value bits check.Check.ExponentBits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (v, e3) := rounds1.leaves
      let s2 := alloc.vec.Vec.deref v
      let e4 ← registered.powers.leaf_table eta s2
      let r2 ← need_equal e3 e4 check.Check.ExponentLeaves
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let e5 ← registered.powers.frobenius_sum rounds1.ya
        ok (core.result.Result.Ok e5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          e.E (core.convert.FromSame Refusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      e.E (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::powers::batched]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.powers.batched_loop.body
  (ya : Array e.E 23#usize) (batch : e.E)
  (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let e1 ← e.E.Insts.CoreOpsArithMulEE.mul sum batch
    let i ← registered.powers.POWERS - 1#usize
    let i1 ← i - j
    let e2 ← Array.index_usize ya i1
    let sum1 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::powers::batched]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.powers.batched_loop
  (iter : core.ops.range.Range Std.Usize) (ya : Array e.E 23#usize)
  (batch : e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => registered.powers.batched_loop.body ya batch iter1
      sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::powers::batched]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.powers.batched
  (ya : Array e.E 23#usize) (batch : e.E) : Result e.E := do
  registered.powers.batched_loop
    { start := 0#usize, «end» := registered.powers.POWERS } ya batch 
    e.E.ZERO

/-- [aggregate_flat_verify_registered::registered::powers::HEIGHT]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.HEIGHT : Result Std.Usize :=
  registered.powers.LOG_BLOCK_WORDS + 4#usize

/-- [aggregate_flat_verify_registered::registered::powers::LOG_BASES]
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.powers.LOG_BASES : Std.Usize := 5#usize

/-- [aggregate_flat_verify_registered::registered::powers::read]:
    Source: 'aggregate/flat-verify/src/registered/powers.rs' -/
def _root_.aggregate_flat_verify_registered.registered.powers.read
  (tr : transcript.whole.Reader) (tree1 : registered.link.Tree) :
  Result ((core.result.Result registered.powers.Rounds Refusal) ×
    transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_es 23#usize tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (batch, tr2) ← transcript.whole.Reader.draw_e tr1
    let twisted ← registered.powers.batched val batch
    let i ← registered.link.Tree.log_places tree1
    let places ← i + 1#usize
    let i1 ← places + registered.powers.LOG_BASES
    let (r1, tr3, twisted1) ← rounds.plains tr2 i1 twisted
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
          val1 { «end» := places }
      let place ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          e.E) val1 { start := places }
      let base ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s1
      let (r2, tr4) ← transcript.whole.Reader.read_e tr3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone place
        let v1 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone base
        let i2 ← registered.powers.HEIGHT
        let (r3, tr5) ←
          link.tree.dense tr4 i2 { row := v, position := v1, value := val2 }
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r4, tr6) ← link.tree.bot tr5 val3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (bits, leaves) := val4
            let (r5, tr7) ← link.leaf_rounds tr6 leaves
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              ok (core.result.Result.Ok
                {
                  ya := val,
                  batch,
                  place,
                  base,
                  twisted := twisted1,
                  value := val2,
                  bits,
                  leaves := val5
                }, tr7)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  registered.powers.Rounds (core.convert.FromSame Refusal)
                  residual
              ok (r6, tr7)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                registered.powers.Rounds (core.convert.FromSame Refusal)
                residual
            ok (r5, tr6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              registered.powers.Rounds (core.convert.FromSame Refusal) residual
          ok (r4, tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            registered.powers.Rounds (core.convert.FromSame Refusal) residual
        ok (r3, tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          registered.powers.Rounds (core.convert.FromSame Refusal) residual
      ok (r2, tr3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        registered.powers.Rounds (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

end aggregate_flat_verify_registered
