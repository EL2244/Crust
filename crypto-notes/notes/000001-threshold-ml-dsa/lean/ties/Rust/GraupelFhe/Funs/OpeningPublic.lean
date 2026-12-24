-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
import Rust.GraupelFhe.Funs.Bgv
import Rust.GraupelFhe.Funs.Kernel
import Rust.GraupelFhe.Funs.Opening
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::new]: loop body 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.public.PublicLimb.new_loop.body
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row_order : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row_order)
  | some j =>
    let i ← kernel.exponent j
    let i1 ← i * k
    let i2 ← kernel.entry i1
    let i3 ← lift (UScalar.cast .U8 i2)
    let a ← Array.update row_order j i3
    ok (cont (iter1, a))

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::new]: loop 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.public.PublicLimb.new_loop
  (iter : core.ops.range.Range Std.Usize) (row_order : Array Std.U8 256#usize)
  (k : Std.Usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, row_order1) => opening.public.PublicLimb.new_loop.body k iter1
      row_order1)
    (iter, row_order)

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::new]:
    Source: 'graupel/fhe/src/opening/public.rs' -/
def _root_.graupel_fhe.opening.public.PublicLimb.new
  (p : Std.U64) (portable : Bool) : Result opening.public.PublicLimb := do
  let tables ← opening.Limb.new p
  let row_order := Array.repeat 256#usize 0#u8
  let s ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  let t ← kernel.Tables.new s p
  let s1 ←
    lift (Array.to_slice (Array.make 3#usize [ 5#usize, 7#usize, 11#usize ]))
  let t1 ← kernel.Tables.new s1 p
  let k ← opening.odd_log t.psi t1.psi p
  let row_order1 ←
    opening.public.PublicLimb.new_loop
      { start := 0#usize, «end» := kernel.ROW } row_order k
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ 7#usize, 11#usize ]))
  let whole ← kernel.Kernel.pick portable s2 p
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  let row ← kernel.Kernel.pick portable s3 p
  ok
    {
      whole,
      rows := tables.rows,
      order := tables.order,
      row,
      row_order := row_order1
    }

/-- [graupel_fhe::opening::public::primes]:
    Source: 'graupel/fhe/src/opening/public.rs' -/
def _root_.graupel_fhe.opening.public.primes : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) bgv.PRIMES
      { «end» := opening.LIMBS }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i ← bgv.LEVELS + 2#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) bgv.PRIMES
      { start := bgv.LEVELS, «end» := i }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicRing}::on]: loop body 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.public.PublicRing.on_loop.body
  (portable : Bool) (primes : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (limbs : alloc.vec.Vec opening.public.PublicLimb) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    opening.public.PublicLimb)) (alloc.vec.Vec opening.public.PublicLimb))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        primes i
    let pl ← opening.public.PublicLimb.new i1 portable
    let limbs1 ← alloc.vec.Vec.push limbs pl
    ok (cont (iter1, limbs1))

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicRing}::on]: loop 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.public.PublicRing.on_loop
  (iter : core.ops.range.Range Std.Usize) (portable : Bool)
  (primes : alloc.vec.Vec Std.U64)
  (limbs : alloc.vec.Vec opening.public.PublicLimb) :
  Result (alloc.vec.Vec opening.public.PublicLimb)
  := do
  loop
    (fun (iter1, limbs1) => opening.public.PublicRing.on_loop.body portable
      primes iter1 limbs1)
    (iter, limbs)

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicRing}::on]:
    Source: 'graupel/fhe/src/opening/public.rs' -/
def _root_.graupel_fhe.opening.public.PublicRing.on
  (portable : Bool) : Result opening.public.PublicRing := do
  let primes ← opening.public.primes
  let i := alloc.vec.Vec.len primes
  let limbs ←
    opening.public.PublicRing.on_loop { start := 0#usize, «end» := i } portable
      primes (alloc.vec.Vec.new opening.public.PublicLimb)
  ok limbs

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicRing}::new]:
    Source: 'graupel/fhe/src/opening/public.rs' -/
def _root_.graupel_fhe.opening.public.PublicRing.new : Result opening.public.PublicRing := do
  opening.public.PublicRing.on false

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::to_own_order]: loop body 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.public.PublicLimb.to_own_order_loop.body
  (self : opening.public.PublicLimb) (slots : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.rows r
    let «at» ← i * kernel.ROW
    let i1 ← «at» + kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := «at», «end» := i1 }
    let i2 ← r * kernel.ROW
    let i3 ← r + 1#usize
    let i4 ← i3 * kernel.ROW
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) slots { start := i2, «end» := i4 }
    let s2 ← opening.scatter s s1 self.order
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::to_own_order]: loop 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.public.PublicLimb.to_own_order_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.public.PublicLimb)
  (slots : Slice Std.U32) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.public.PublicLimb.to_own_order_loop.body self
      slots iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::to_own_order]:
    Source: 'graupel/fhe/src/opening/public.rs' -/
def _root_.graupel_fhe.opening.public.PublicLimb.to_own_order
  (self : opening.public.PublicLimb) (slots : Slice Std.U32)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← opening.DEGREE
  let i1 ← i / kernel.ROW
  opening.public.PublicLimb.to_own_order_loop { start := 0#usize, «end» := i1 }
    self slots out

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::to_common_order]: loop body 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.opening.public.PublicLimb.to_common_order_loop.body
  (self : opening.public.PublicLimb) (own : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.rows r
    let «at» ← i * kernel.ROW
    let i1 ← r * kernel.ROW
    let i2 ← r + 1#usize
    let i3 ← i2 * kernel.ROW
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i1, «end» := i3 }
    let i4 ← «at» + kernel.ROW
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) own { start := «at», «end» := i4 }
    let s2 ← opening.gather s s1 self.order
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::to_common_order]: loop 0:
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[rust_loop]
def _root_.graupel_fhe.opening.public.PublicLimb.to_common_order_loop
  (iter : core.ops.range.Range Std.Usize) (self : opening.public.PublicLimb)
  (own : Slice Std.U32) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => opening.public.PublicLimb.to_common_order_loop.body
      self own iter1 out1)
    (iter, out)

/-- [graupel_fhe::opening::public::{graupel_fhe::opening::public::PublicLimb}::to_common_order]:
    Source: 'graupel/fhe/src/opening/public.rs' -/
def _root_.graupel_fhe.opening.public.PublicLimb.to_common_order
  (self : opening.public.PublicLimb) (own : Slice Std.U32)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← opening.DEGREE
  let i1 ← i / kernel.ROW
  opening.public.PublicLimb.to_common_order_loop
    { start := 0#usize, «end» := i1 } self own out

end graupel_fhe
