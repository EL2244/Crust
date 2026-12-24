-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesSetup.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::leaves::BEHIND]
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.leaves.BEHIND : Std.Usize := 48#usize

/-- [glaze_lasting_samples::setup::leaves::EXTRA]
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.leaves.EXTRA : Result Std.U64 := do
  let c ← params.LEAF
  let a := c.extra
  Array.index_usize a 0#usize

/-- [glaze_lasting_samples::setup::leaves::label]:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
def _root_.glaze_lasting_samples.setup.leaves.label
  (sid : Array Std.U8 64#usize) (prover : Std.Usize) (verifier : Std.Usize)
  («using» : Std.U8) :
  Result glaze_lasting.lanes.Prefix
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U8 prover)
  let i1 ← lift (UScalar.cast .U8 verifier)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, «using» ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  glaze_lasting.lanes.Prefix.new (Rust.toStr "glaze-samples/tree-leaf") s2

/-- [glaze_lasting_samples::setup::leaves::part]:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
def _root_.glaze_lasting_samples.setup.leaves.part
  (bytes : Slice Std.U8) (i : Std.Usize) :
  Result moulin_mpc.ring.int192.I192
  := do
  let i1 ← 2#usize * i
  let i2 ← glaze_lasting.lanes.word bytes i1
  let i3 ← 2#usize * i
  let i4 ← i3 + 1#usize
  let i5 ← glaze_lasting.lanes.word bytes i4
  ok (Array.make 3#usize [ i2, i5, 0#u64 ])

/-- [glaze_lasting_samples::setup::leaves::joined]:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
def _root_.glaze_lasting_samples.setup.leaves.joined
  (parts : Slice moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  let i ← Slice.index_usize parts 2#usize
  let i1 ← wide.reduce i
  let i2 ← moulin_mpc.ring.int192.I192.pow2 128#u32
  let i3 ← wide.times i1 i2
  let i4 ← Slice.index_usize parts 1#usize
  let high ← moulin_mpc.ring.int192.I192.add i3 i4
  let i5 ← wide.reduce high
  let i6 ← moulin_mpc.ring.int192.I192.pow2 128#u32
  let i7 ← wide.times i5 i6
  let i8 ← Slice.index_usize parts 0#usize
  let i9 ← moulin_mpc.ring.int192.I192.add i7 i8
  wide.reduce i9

/-- [glaze_lasting_samples::setup::leaves::residue]:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
def _root_.glaze_lasting_samples.setup.leaves.residue
  (bytes : Slice Std.U8) : Result moulin_mpc.ring.int192.I192 := do
  let i ← setup.leaves.part bytes 0#usize
  let i1 ← setup.leaves.part bytes 1#usize
  let i2 ← setup.leaves.part bytes 2#usize
  let s ← lift (Array.to_slice (Array.make 3#usize [ i, i1, i2 ]))
  setup.leaves.joined s

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop0.body
  {K : Std.Usize} (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array setup.leaves.Sums K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    setup.leaves.Sums K)) (Array setup.leaves.Sums K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 count
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) v
    massert (k < K)
    let (s1, index_mut_back) ← Array.index_mut_usize out k
    let out1 := index_mut_back s1
    let (s2, index_mut_back1) ← Array.index_mut_usize out1 k
    let a := index_mut_back1 { s2 with long := s }
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (out : Array setup.leaves.Sums K) :
  Result (Array setup.leaves.Sums K)
  := do
  loop
    (fun (iter1, out1) => setup.leaves.sums_loop0.body count iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 3:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop0_loop0.body
  (nodes : Slice Std.U8) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U64 4#usize) 4#usize))) (zeroize.Zeroizing (Array (Array
    Std.U64 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some i =>
    let i1 ← 4#usize * y
    let i2 ← i1 + i
    let i3 ← glaze_lasting.lanes.word nodes i2
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) seeds
    let i4 ← y % 4#usize
    let (a1, index_mut_back) ← Array.index_mut_usize a i
    let a2 ← Array.update a1 i4 i3
    let a3 := index_mut_back a2
    let z := deref_mut_back a3
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 3:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice Std.U8)
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  (y : Std.Usize) :
  Result (zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize))
  := do
  loop
    (fun (iter1, seeds1) => setup.leaves.sums_loop1_loop0_loop0.body nodes y
      iter1 seeds1)
    (iter, seeds)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 4:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop0_loop1.body
  {K : Std.Usize} (weights : Slice (Array Std.I32 K)) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I32 4#usize) K))) (zeroize.Zeroizing (Array (Array
    Std.I32 4#usize) K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let a ← Slice.index_usize weights y
    let i ← Array.index_usize a k
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize K (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) w
    let i1 ← y % 4#usize
    let (a2, index_mut_back) ← Array.index_mut_usize a1 k
    let a3 ← Array.update a2 i1 i
    let a4 := index_mut_back a3
    let z := deref_mut_back a4
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 4:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop0_loop1
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.I32 K))
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) (y : Std.Usize) :
  Result (zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  := do
  loop
    (fun (iter1, w1) => setup.leaves.sums_loop1_loop0_loop1.body weights y
      iter1 w1)
    (iter, w)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop0.body
  {K : Std.Usize} (nodes : Slice Std.U8) (names : Slice Std.U64)
  (weights : Slice (Array Std.I32 K)) (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (heads : zeroize.Zeroizing (Array Std.U64 4#usize))
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I32 4#usize) K)) × (zeroize.Zeroizing (Array Std.U64
    4#usize)) × (zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize)))
    ((zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) × (zeroize.Zeroizing
    (Array Std.U64 4#usize)) × (zeroize.Zeroizing (Array (Array Std.U64
    4#usize) 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, heads, seeds))
  | some y =>
    let i := Slice.len names
    if y < i
    then
      let i1 ← Slice.index_usize names y
      let (a, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) heads
      let i2 ← y % 4#usize
      let a1 ← Array.update a i2 i1
      let seeds1 ←
        setup.leaves.sums_loop1_loop0_loop0
          { start := 0#usize, «end» := 4#usize } nodes seeds y
      let w1 ←
        setup.leaves.sums_loop1_loop0_loop1 { start := 0#usize, «end» := K }
          weights w y
      let z := deref_mut_back a1
      ok (cont (iter1, w1, z, seeds1))
    else ok (cont (iter1, w, heads, seeds))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice Std.U8) (names : Slice Std.U64)
  (weights : Slice (Array Std.I32 K))
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (heads : zeroize.Zeroizing (Array Std.U64 4#usize))
  (seeds : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 4#usize)) :
  Result ((zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) ×
    (zeroize.Zeroizing (Array Std.U64 4#usize)) × (zeroize.Zeroizing (Array
    (Array Std.U64 4#usize) 4#usize)))
  := do
  loop
    (fun (iter1, w1, heads1, seeds1) => setup.leaves.sums_loop1_loop0.body
      nodes names weights iter1 w1 heads1 seeds1)
    (iter, w, heads, seeds)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 6:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop1_loop0.body
  {K : Std.Usize} (words : zeroize.Zeroizing (Array Std.U64 96#usize))
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) (x : Std.Usize)
  (k : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192))) (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some l =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 96#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let i1 ← 8#usize * i
    let i2 ← i1 + l
    let i3 ← Array.index_usize a i2
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 96#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let i4 ← 8#usize * i
    let i5 ← i4 + 4#usize
    let i6 ← i5 + l
    let i7 ← Array.index_usize a1 i6
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) parts
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v x
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize K (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) w
    let a3 ← Array.index_usize a2 k
    let i9 ← Array.index_usize a3 l
    let i10 ← lift (IScalar.cast .I64 i9)
    let i11 ←
      moulin_mpc.ring.int192.I192.mul_i64
        (Array.make 3#usize [ i3, i7, 0#u64 ]) i10
    let i12 ← moulin_mpc.ring.int192.I192.add i8 i11
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) parts
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 x
    let v2 := index_mut_back i12
    let parts1 := deref_mut_back v2
    ok (cont (iter1, parts1))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 6:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop1_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (words : zeroize.Zeroizing (Array Std.U64 96#usize))
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) (x : Std.Usize)
  (k : Std.Usize) (i : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, parts1) => setup.leaves.sums_loop1_loop1_loop0.body words w x
      k i iter1 parts1)
    (iter, parts)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 5:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop1.body
  {K : Std.Usize} (words : zeroize.Zeroizing (Array Std.U64 96#usize))
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192))) (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some x =>
    let i ← 3#usize * params.OWN_LANES
    let k ← x / i
    let i1 ← 3#usize * params.OWN_LANES
    let i2 ← x % i1
    let parts1 ←
      setup.leaves.sums_loop1_loop1_loop0
        { start := 0#usize, «end» := 4#usize } parts words w x k i2
    ok (cont (iter1, parts1))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 5:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop1
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (words : zeroize.Zeroizing (Array Std.U64 96#usize))
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, parts1) => setup.leaves.sums_loop1_loop1.body words w iter1
      parts1)
    (iter, parts)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 8:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2_loop0.body
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.I32 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    4#usize)) (Array Std.I32 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some l =>
    let i ← Array.index_usize a l
    let i1 ← Array.index_usize b l
    let i2 ← setup.leaves.EXTRA
    let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U64.wrapping_add i i3)
    let i5 ← lift (UScalar.hcast .I32 i4)
    let i6 ← setup.leaves.EXTRA
    let i7 ← 1#u64 + i6
    let i8 ← i7 * moulin_core.gauss.scan.BIAS
    let i9 ← lift (UScalar.hcast .I32 i8)
    let i10 ← lift (core.num.I32.wrapping_sub i5 i9)
    let a1 ← Array.update r l i10
    ok (cont (iter1, a1))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 8:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 4#usize)
  (b : Array Std.U64 4#usize) (r : Array Std.I32 4#usize) :
  Result (Array Std.I32 4#usize)
  := do
  loop
    (fun (iter1, r1) => setup.leaves.sums_loop1_loop2_loop0.body a b iter1 r1)
    (iter, r)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 10:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2_loop1_loop0.body
  {K : Std.Usize} (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (r : Array Std.I32 4#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Array.index_usize r l
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize K (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) w
    let a1 ← Array.index_usize a k
    let i1 ← Array.index_usize a1 l
    let i2 ← lift (core.num.I32.wrapping_mul i i1)
    let sum1 ← lift (core.num.I32.wrapping_add sum i2)
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 10:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2_loop1_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (r : Array Std.I32 4#usize) (k : Std.Usize) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => setup.leaves.sums_loop1_loop2_loop1_loop0.body w r k
      iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 9:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2_loop1.body
  {K : Std.Usize} (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (i : Std.Usize) (r : Array Std.I32 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array setup.leaves.Sums K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    setup.leaves.Sums K)) (Array setup.leaves.Sums K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s ← Array.index_usize out k
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s.long
    let sum ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v i
    let sum1 ←
      setup.leaves.sums_loop1_loop2_loop1_loop0
        { start := 0#usize, «end» := 4#usize } w r k sum
    let (s1, index_mut_back) ← Array.index_mut_usize out k
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s1.long
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        v1 i
    let v2 := index_mut_back1 sum1
    let s2 := deref_mut_back v2
    let a := index_mut_back { s1 with long := s2 }
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 9:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2_loop1
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : Array setup.leaves.Sums K)
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K)) (i : Std.Usize)
  (r : Array Std.I32 4#usize) :
  Result (Array setup.leaves.Sums K)
  := do
  loop
    (fun (iter1, out1) => setup.leaves.sums_loop1_loop2_loop1.body w i r iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 7:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2.body
  {K : Std.Usize} (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (iter : core.ops.range.Range Std.Usize) (out : Array setup.leaves.Sums K)
  (scan1 : gauss.scan.Scan) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    setup.leaves.Sums K) × gauss.scan.Scan) (Array setup.leaves.Sums K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, scan2) ← gauss.scan.Scan.next scan1
    let (b, scan3) ← gauss.scan.Scan.next scan2
    let r := Array.repeat 4#usize 0#i32
    let r1 ←
      setup.leaves.sums_loop1_loop2_loop0
        { start := 0#usize, «end» := 4#usize } a b r
    let out1 ←
      setup.leaves.sums_loop1_loop2_loop1 { start := 0#usize, «end» := K } out
        w i r1
    ok (cont (iter1, out1, scan3))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 7:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1_loop2
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : Array setup.leaves.Sums K)
  (w : zeroize.Zeroizing (Array (Array Std.I32 4#usize) K))
  (scan1 : gauss.scan.Scan) :
  Result (Array setup.leaves.Sums K)
  := do
  loop
    (fun (iter1, out1, scan2) => setup.leaves.sums_loop1_loop2.body w iter1
      out1 scan2)
    (iter, out, scan1)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1.body
  {K : Std.Usize} (label : glaze_lasting.lanes.Prefix) (nodes : Slice Std.U8)
  (names : Slice Std.U64) (weights : Slice (Array Std.I32 K))
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array setup.leaves.Sums K)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (words : zeroize.Zeroizing (Array Std.U64 96#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    setup.leaves.Sums K) × (zeroize.Zeroizing (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)) × (zeroize.Zeroizing (Array Std.U64
    96#usize))) ((Array setup.leaves.Sums K) × (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, parts))
  | some first =>
    let a := Array.repeat 4#usize 0#i32
    let a1 := Array.repeat K a
    let w ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize K
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes))) a1
    let a2 := Array.repeat 4#usize 0#u64
    let heads ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a2
    let a3 := Array.repeat 4#usize 0#u64
    let a4 := Array.repeat 4#usize a3
    let seeds ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes))) a4
    let i ← 4#usize * first
    let i1 ← 4#usize * first
    let i2 ← i1 + 4#usize
    let (w1, heads1, seeds1) ←
      setup.leaves.sums_loop1_loop0 { start := i, «end» := i2 } nodes names
        weights w heads seeds
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) heads1
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize 4#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) seeds1
    let streams ← hash.Four.new label a5 a6
    let (a7, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 96#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a7 ()
    let (streams1, s1) ← hash.Four.words streams s
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) parts
    let i3 := alloc.vec.Vec.len v
    let a8 := index_mut_back s1
    let words1 := deref_mut_back a8
    let parts1 ←
      setup.leaves.sums_loop1_loop1 { start := 0#usize, «end» := i3 } parts
        words1 w1
    let scan1 ← gauss.scan.Scan.new streams1
    let out1 ←
      setup.leaves.sums_loop1_loop2 { start := 0#usize, «end» := count } out w1
        scan1
    ok (cont (iter1, out1, parts1, words1))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop1
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (label : glaze_lasting.lanes.Prefix) (nodes : Slice Std.U8)
  (names : Slice Std.U64) (weights : Slice (Array Std.I32 K))
  (count : Std.Usize) (out : Array setup.leaves.Sums K)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (words : zeroize.Zeroizing (Array Std.U64 96#usize)) :
  Result ((Array setup.leaves.Sums K) × (zeroize.Zeroizing (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)))
  := do
  loop
    (fun (iter1, out1, parts1, words1) => setup.leaves.sums_loop1.body label
      nodes names weights count iter1 out1 parts1 words1)
    (iter, out, parts, words)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 12:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop2_loop0.body
  {K : Std.Usize}
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array setup.leaves.Sums K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    setup.leaves.Sums K)) (Array setup.leaves.Sums K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← params.OWN_LANES * k
    let i1 ← i + m
    let «at» ← 3#usize * i1
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) parts
    let i2 ← «at» + 3#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_mpc.ring.int192.I192) v { start := «at», «end» := i2 }
    let i3 ← setup.leaves.joined s
    let (s1, index_mut_back) ← Array.index_mut_usize out k
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s1.masks
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 m
    let v2 := index_mut_back1 i3
    let s2 := deref_mut_back v2
    let a := index_mut_back { s1 with masks := s2 }
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 12:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop2_loop0
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : Array setup.leaves.Sums K)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (k : Std.Usize) :
  Result (Array setup.leaves.Sums K)
  := do
  loop
    (fun (iter1, out1) => setup.leaves.sums_loop2_loop0.body parts k iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::leaves::sums]: loop body 11:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop2.body
  {K : Std.Usize}
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize) (out : Array setup.leaves.Sums K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    setup.leaves.Sums K)) (Array setup.leaves.Sums K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
        moulin_mpc.ring.int192.I192.ZERO params.OWN_LANES
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
    massert (k < K)
    let (s1, index_mut_back) ← Array.index_mut_usize out k
    let out1 := index_mut_back s1
    let (s2, index_mut_back1) ← Array.index_mut_usize out1 k
    let a := index_mut_back1 { s2 with masks := s }
    let out2 ←
      setup.leaves.sums_loop2_loop0
        { start := 0#usize, «end» := params.OWN_LANES } a parts k
    ok (cont (iter1, out2))

/-- [glaze_lasting_samples::setup::leaves::sums]: loop 11:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.leaves.sums_loop2
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : Array setup.leaves.Sums K)
  (parts : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (Array setup.leaves.Sums K)
  := do
  loop
    (fun (iter1, out1) => setup.leaves.sums_loop2.body parts iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::leaves::sums]:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
def _root_.glaze_lasting_samples.setup.leaves.sums
  {K : Std.Usize} (label : glaze_lasting.lanes.Prefix) (nodes : Slice Std.U8)
  (names : Slice Std.U64) (weights : Slice (Array Std.I32 K))
  (count : Std.Usize) (out : Array setup.leaves.Sums K) :
  Result (Array setup.leaves.Sums K)
  := do
  let i ← K * 3#usize
  let i1 ← i * params.OWN_LANES
  let v ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO i1
  let parts ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) v
  let a := Array.repeat 96#usize 0#u64
  let words ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 96#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  let out1 ← setup.leaves.sums_loop0 { start := 0#usize, «end» := K } count out
  let i2 := Slice.len names
  let i3 ← core.num.Usize.div_ceil i2 4#usize
  let (out2, parts1) ←
    setup.leaves.sums_loop1 { start := 0#usize, «end» := i3 } label nodes names
      weights count out1 parts words
  setup.leaves.sums_loop2 { start := 0#usize, «end» := K } out2 parts1

/-- [glaze_lasting_samples::setup::leaves::{glaze_lasting_samples::setup::leaves::Sums}::empty]:
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
def _root_.glaze_lasting_samples.setup.leaves.Sums.empty : Result setup.leaves.Sums := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.I32)
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
      (alloc.vec.Vec.new moulin_mpc.ring.int192.I192)
  ok { long := s, masks := s1 }

end glaze_lasting_samples
