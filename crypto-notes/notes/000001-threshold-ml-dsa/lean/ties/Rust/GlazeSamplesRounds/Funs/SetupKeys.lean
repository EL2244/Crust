-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesRounds.Types
import Rust.GlazeSamplesRounds.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::keys::USES]
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.keys.USES : Array Std.U8 2#usize := Array.make 2#usize [ 0#u8, 3#u8 ]

/-- [glaze_lasting_samples::setup::keys::HALF]
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.keys.HALF : Result Std.I32 := do
  let i ← params.DIFFERENCE_BITS - 1#u32
  1#i32 <<< i

/-- [glaze_lasting_samples::setup::keys::vectors]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.vectors
  (shape : setup.shape.Shape) (sid : Array Std.U8 64#usize)
  (prover : Std.Usize) :
  Result inner.Vectors
  := do
  let i ← params.Form.impl.own shape.form
  let i1 ← setup.shape.Shape.places shape
  inner.Vectors.new
    { setup := sid, prover, run := sid, «using» := inner.Use.Setup } i 0#usize
    i1

/-- [glaze_lasting_samples::setup::keys::name]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.name
  (column : Std.Usize) (depth : Std.Usize) (leaf : Std.U64) :
  Result Std.U64
  := do
  let i ← lift (UScalar.cast .U64 column)
  let i1 ← lift (UScalar.cast .U64 depth)
  let i2 ← i1 <<< 8#i32
  let i3 ← lift (i ||| i2)
  let i4 ← leaf <<< 16#i32
  ok (i3 ||| i4)

/-- [glaze_lasting_samples::setup::keys::offset]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.offset
  (shape : setup.shape.Shape) (tree : Std.Usize) : Result Std.I32 := do
  if tree = 0#usize
  then
    let a ← params.Form.impl.depths shape.form
    let i ← Array.index_usize a 0#usize
    let i1 ← i - 1#usize
    1#i32 <<< i1
  else ok 0#i32

/-- [glaze_lasting_samples::setup::keys::outside]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.outside (x : Std.I32) (bits : Std.U32) : Result Std.U32 := do
  let i ← bits - 1#u32
  let i1 ← 1#i32 <<< i
  let i2 ← lift (core.num.I32.wrapping_add x i1)
  let i3 ← lift (IScalar.hcast .U32 i2)
  i3 >>> bits

/-- [glaze_lasting_samples::setup::keys::values]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.values_loop.body
  (row : moulin_mpc.mac.Rows)
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) g
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v l
    let i1 ← n + l
    let f ← moulin_mpc.mac.Rows.mask row 0#usize i1
    let i2 ← glaze_lasting.draws.near i f
    let z ← glaze_lasting.zq.Zq.from_big i2
    let out1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes out z
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::keys::values]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.values_loop
  (iter : core.ops.range.Range Std.Usize) (row : moulin_mpc.mac.Rows)
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (n : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, out1) => setup.keys.values_loop.body row g n iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::keys::values]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.values
  (pairs : glaze_lasting.pairs.Pairs) (draws : glaze_lasting.draws.Draws)
  (digest : Array Std.U8 64#usize) (tied : Slice glaze_lasting.zq.Zq)
  (row : moulin_mpc.mac.Rows) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let g ←
    glaze_lasting.draws.Draws.chain draws (Rust.toStr "g") 0#usize params.TIE
      params.TIE_LANES
  let n := Slice.len tied
  let i ← n + params.TIE_LANES
  let i1 ← i + 1#usize
  let i2 ← i1 + params.TOSSED
  let v := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i2
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let out1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes out tied
  let out2 ←
    setup.keys.values_loop { start := 0#usize, «end» := params.TIE_LANES } row
      g n out1
  let out3 ←
    moulin_core.secret.SecretVec.push
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes out2
      glaze_lasting.zq.Zq.ZERO
  let s ← lift (Array.to_slice digest)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out3
  let i3 ← n + params.TIE_LANES
  let (s2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      glaze_lasting.zq.Zq) v1 { start := i3 }
  let s3 ←
    glaze_lasting.pairs.Pairs.add_zero_q pairs (Rust.toStr "glaze-lasting/mask-pad")
      s1 s2
  let v2 := index_mut_back s3
  let out4 := deref_mut_back v2
  let s4 ←
    glaze_lasting.draws.Draws.uniform_q draws (Rust.toStr "mu") 0#usize
      params.TOSSED
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v3
  moulin_core.secret.SecretVec.extend_from_slice
    glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes out4 s5

/-- [glaze_lasting_samples::setup::keys::by_column]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.by_column_loop.body
  (trees : Slice Std.I32) (half : Std.Usize) (factor : Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Slice.index_usize trees x
    let i1 ← lift (core.num.I32.wrapping_mul i factor)
    let i2 ← half + x
    let i3 ← Slice.index_usize trees i2
    let i4 ← lift (core.num.I32.wrapping_add i1 i3)
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) v
        x
    let v1 := index_mut_back i4
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::keys::by_column]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.by_column_loop
  (iter : core.ops.range.Range Std.Usize) (trees : Slice Std.I32)
  (half : Std.Usize) (factor : Std.I32)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, out1) => setup.keys.by_column_loop.body trees half factor
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::keys::by_column]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.by_column
  (shape : setup.shape.Shape) (trees : Slice Std.I32) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  := do
  let i := Slice.len trees
  let half ← i / 2#usize
  let a ← params.Form.impl.depths shape.form
  let i1 ← Array.index_usize a 1#usize
  let factor ← 1#i32 <<< i1
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 half
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v
  setup.keys.by_column_loop { start := 0#usize, «end» := half } trees half
    factor out

/-- [glaze_lasting_samples::setup::keys::passing]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.passing_loop.body
  (x : Slice Std.I32) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← setup.keys.outside i1 bits
    let over1 ← lift («over» ||| i2)
    ok (cont (iter1, over1))

/-- [glaze_lasting_samples::setup::keys::passing]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.passing_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32) (bits : Std.U32)
  («over» : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) => setup.keys.passing_loop.body x bits iter1 over1)
    (iter, «over»)

/-- [glaze_lasting_samples::setup::keys::passing]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.passing
  (x : Slice Std.I32) (bits : Std.U32) : Result Std.U32 := do
  let i := Slice.len x
  let «over» ←
    setup.keys.passing_loop { start := 0#usize, «end» := i } x bits 0#u32
  core.hint.black_box «over»

/-- [glaze_lasting_samples::setup::keys::nodes]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.nodes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v x
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ← 32#usize * x
    let i1 ← x + 1#usize
    let i2 ← 32#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v1 := index_mut_back a1
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::keys::nodes]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.nodes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, out1) => setup.keys.nodes_loop.body bytes iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::keys::nodes]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.nodes
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  setup.keys.nodes_loop { start := 0#usize, «end» := count } bytes out

/-- [glaze_lasting_samples::setup::keys::grown]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.grown_loop.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (t : Std.Usize)
  (c : Std.Usize) (depths : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize) (names : alloc.vec.Vec Std.U64)
  (weights : alloc.vec.Vec (Array Std.I32 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (Array Std.I32 2#usize))) ((alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (Array Std.I32 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, weights))
  | some y =>
    let i2 ← Array.index_usize depths t
    let i3 ← lift (UScalar.cast .U64 y)
    let i4 ← setup.keys.name c i2 i3
    let names1 ← alloc.vec.Vec.push names i4
    let i5 ← lift (UScalar.hcast .I32 y)
    let i6 ← setup.keys.offset { form := f, threshold := i, parties := i1 } t
    let i7 ← i5 - i6
    let weights1 ←
      alloc.vec.Vec.push weights (Array.make 2#usize [ 1#i32, i7 ] : Array
        Std.I32 2#usize)
    ok (cont (iter1, names1, weights1))

/-- [glaze_lasting_samples::setup::keys::grown]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.grown_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (t : Std.Usize) (c : Std.Usize)
  (depths : Array Std.Usize 2#usize) (names : alloc.vec.Vec Std.U64)
  (weights : alloc.vec.Vec (Array Std.I32 2#usize)) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Array Std.I32 2#usize)))
  := do
  loop
    (fun (iter1, names1, weights1) => setup.keys.grown_loop.body f i i1 t c
      depths iter1 names1 weights1)
    (iter, names, weights)

/-- [glaze_lasting_samples::setup::keys::grown]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.grown
  (shape : setup.shape.Shape) (sid : Array Std.U8 64#usize)
  (a : Array Std.Usize 2#usize) (x : Std.Usize) (root : Array Std.U8 32#usize)
  :
  Result (Array setup.leaves.Sums 2#usize)
  := do
  let own ← Array.index_usize a 0#usize
  let h ← Array.index_usize a 1#usize
  let t ← x / params.COLUMNS
  let c ← x % params.COLUMNS
  let depths ← params.Form.impl.depths shape.form
  let i ← Array.index_usize setup.keys.USES t
  let n ← glaze_lasting.trees.Names.new sid own h i
  let i1 ← Array.index_usize depths t
  let nodes ← glaze_lasting.trees.leaves n i1 c root
  let s ← setup.leaves.Sums.empty
  let s1 ← setup.leaves.Sums.empty
  let i2 ← Array.index_usize depths t
  let i3 ← 1#usize <<< i2
  let (names, weights) ←
    setup.keys.grown_loop { start := 0#usize, «end» := i3 } shape.form
      shape.threshold shape.parties t c depths (alloc.vec.Vec.new Std.U64)
      (alloc.vec.Vec.new (Array Std.I32 2#usize))
  let i4 ← Array.index_usize setup.keys.USES t
  let label ← setup.leaves.label sid own h i4
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) nodes
  let s2 := alloc.vec.Vec.deref v
  let s3 := alloc.vec.Vec.deref names
  let s4 := alloc.vec.Vec.deref weights
  let i5 ← params.Form.long shape.form
  setup.leaves.sums label s2 s3 s4 i5 (Array.make 2#usize [ s, s1 ])

/-- [glaze_lasting_samples::setup::keys::known]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.known_loop.body
  (t : Std.Usize) (c : Std.Usize) (depths : Array Std.Usize 2#usize)
  (delta : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (names : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (weights : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 1#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
    1#usize)))) ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 1#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, weights))
  | some y =>
    let i ← Array.index_usize depths t
    let i1 ← lift (UScalar.cast .U64 y)
    let i2 ← lift (i1 ^^^ delta)
    let i3 ← setup.keys.name c i i2
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) names
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        y
    let i4 ← lift (UScalar.hcast .I32 delta)
    let i5 ← lift (UScalar.cast .U64 y)
    let i6 ← lift (i5 ^^^ delta)
    let i7 ← lift (UScalar.hcast .I32 i6)
    let i8 ← lift (core.num.I32.wrapping_sub i4 i7)
    let (v1, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 1#usize
        (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) weights
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 1#usize)) v1 y
    let v2 := index_mut_back1 (Array.make 1#usize [ i8 ])
    let weights1 := deref_mut_back1 v2
    let v3 := index_mut_back i3
    let names1 := deref_mut_back v3
    ok (cont (iter1, names1, weights1))

/-- [glaze_lasting_samples::setup::keys::known]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.known_loop
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (c : Std.Usize)
  (depths : Array Std.Usize 2#usize) (delta : Std.U64)
  (names : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (weights : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 1#usize))) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I32 1#usize))))
  := do
  loop
    (fun (iter1, names1, weights1) => setup.keys.known_loop.body t c depths
      delta iter1 names1 weights1)
    (iter, names, weights)

/-- [glaze_lasting_samples::setup::keys::known]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.known
  (shape : setup.shape.Shape) (sid : Array Std.U8 64#usize)
  (a : Array Std.Usize 2#usize) (x : Std.Usize)
  (held : glaze_lasting.trees.Punctured) :
  Result (Array setup.leaves.Sums 1#usize)
  := do
  let j ← Array.index_usize a 0#usize
  let own ← Array.index_usize a 1#usize
  let t ← x / params.COLUMNS
  let c ← x % params.COLUMNS
  let depths ← params.Form.impl.depths shape.form
  let i ← Array.index_usize setup.keys.USES t
  let n ← glaze_lasting.trees.Names.new sid j own i
  let i1 ← Array.index_usize depths t
  let nodes ← glaze_lasting.trees.turned_leaves n i1 c held
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U16.Insts.ZeroizeDefaultIsZeroes) held.digits
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v c
  let delta ← lift (UScalar.cast .U64 i2)
  let i3 ← Array.index_usize depths t
  let count ← 1#usize <<< i3
  let s ← setup.leaves.Sums.empty
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let names ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 1#usize core.clone.CloneI32)
      (Array.make 1#usize [ 0#i32 ]) count
  let weights ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 1#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v2
  let (names1, weights1) ←
    setup.keys.known_loop { start := 0#usize, «end» := count } t c depths delta
      names weights
  let i4 ← Array.index_usize setup.keys.USES t
  let label ← setup.leaves.label sid j own i4
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) nodes
  let s1 := alloc.vec.Vec.deref v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) names1
  let s2 := alloc.vec.Vec.deref v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 1#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) weights1
  let s3 := alloc.vec.Vec.deref v5
  let i5 ← params.Form.long shape.form
  setup.leaves.sums label s1 s2 s3 i5 (Array.make 1#usize [ s ])

/-- [glaze_lasting_samples::setup::keys::differences]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.differences_loop.body
  (secret : Slice Std.I32) (sum : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize secret i
    let i2 ← Slice.index_usize sum i
    let i3 ← lift (core.num.I32.wrapping_sub i1 i2)
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) v
        i
    let v1 := index_mut_back i3
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::keys::differences]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.differences_loop
  (iter : core.ops.range.Range Std.Usize) (secret : Slice Std.I32)
  (sum : Slice Std.I32)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, out1) => setup.keys.differences_loop.body secret sum iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::keys::differences]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.differences
  (secret : Slice Std.I32) (sum : Slice Std.I32) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  := do
  let i := Slice.len secret
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len secret
  setup.keys.differences_loop { start := 0#usize, «end» := i1 } secret sum out

/-- [glaze_lasting_samples::setup::keys::less]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.less_loop.body
  (masks : Slice moulin_mpc.ring.int192.I192)
  (sum : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize masks m
    let i1 ← Slice.index_usize sum m
    let i2 ← moulin_mpc.ring.int192.I192.sub i i1
    let i3 ← wide.reduce i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v m
    let v1 := index_mut_back i3
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::keys::less]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.less_loop
  (iter : core.ops.range.Range Std.Usize)
  (masks : Slice moulin_mpc.ring.int192.I192)
  (sum : Slice moulin_mpc.ring.int192.I192)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => setup.keys.less_loop.body masks sum iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::keys::less]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.less
  (masks : Slice moulin_mpc.ring.int192.I192)
  (sum : Slice moulin_mpc.ring.int192.I192) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let v ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO params.OWN_LANES
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
  setup.keys.less_loop { start := 0#usize, «end» := params.OWN_LANES } masks
    sum out

/-- [glaze_lasting_samples::setup::keys::more]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.more_loop.body
  (sum : Slice moulin_mpc.ring.int192.I192)
  (moves : Slice moulin_mpc.ring.int192.I192) (factor : Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize sum m
    let i1 ← Slice.index_usize moves m
    let i2 ← lift (IScalar.cast .I64 factor)
    let i3 ← moulin_mpc.ring.int192.I192.mul_i64 i1 i2
    let i4 ← moulin_mpc.ring.int192.I192.add i i3
    let i5 ← wide.reduce i4
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v m
    let v1 := index_mut_back i5
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::keys::more]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.more_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice moulin_mpc.ring.int192.I192)
  (moves : Slice moulin_mpc.ring.int192.I192) (factor : Std.I32)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => setup.keys.more_loop.body sum moves factor iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::keys::more]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.more
  (sum : Slice moulin_mpc.ring.int192.I192)
  (moves : Slice moulin_mpc.ring.int192.I192) (factor : Std.I32) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let v ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO params.OWN_LANES
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
  setup.keys.more_loop { start := 0#usize, «end» := params.OWN_LANES } sum
    moves factor out

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::new]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.Own.new_loop0.body
  (drawn : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (iter : core.ops.range.Range Std.Usize)
  (secret : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done secret)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) drawn
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v i
    let i2 ← moulin_mpc.ring.int192.I192.low_i64 i1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) secret
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        v1 i
    let i3 ← lift (IScalar.cast .I32 i2)
    let v2 := index_mut_back i3
    let secret1 := deref_mut_back v2
    ok (cont (iter1, secret1))

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::new]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.Own.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (drawn : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192))
  (secret : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, secret1) => setup.keys.Own.new_loop0.body drawn iter1 secret1)
    (iter, secret)

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::new]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.Own.new_loop1.body
  (bytes : zeroize.Zeroizing (Array Std.U8 192#usize))
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some m =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 192#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let i ← setup.leaves.BEHIND * m
    let i1 ← m + 1#usize
    let i2 ← setup.leaves.BEHIND * i1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i, «end» := i2 }
    let i3 ← setup.leaves.residue s
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) masks
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v m
    let v1 := index_mut_back i3
    let masks1 := deref_mut_back v1
    ok (cont (iter1, masks1))

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::new]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.Own.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (masks : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192))
  (bytes : zeroize.Zeroizing (Array Std.U8 192#usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, masks1) => setup.keys.Own.new_loop1.body bytes iter1 masks1)
    (iter, masks)

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::new]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.Own.new
  (shape : setup.shape.Shape) (sid : Array Std.U8 64#usize) (own : Std.Usize)
  (draws : glaze_lasting.draws.Draws)
  (values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (setup.keys.Own × (alloc.vec.Vec Std.U8))
  := do
  let i ← params.Form.long shape.form
  let drawn ←
    glaze_lasting.draws.Draws.chain draws (Rust.toStr "os") 0#usize params.OWN i
  let n ← params.Form.long shape.form
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 n
  let secret ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO params.OWN_LANES
  let masks ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v1
  let secret1 ←
    setup.keys.Own.new_loop0 { start := 0#usize, «end» := n } drawn secret
  let a := Array.repeat 192#usize 0#u8
  let bytes ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 192#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 192#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s1 ← glaze_lasting.draws.Draws.bytes draws (Rust.toStr "mask") 0#usize s
  let a2 := index_mut_back s1
  let bytes1 := deref_mut_back a2
  let masks1 ←
    setup.keys.Own.new_loop1 { start := 0#usize, «end» := params.OWN_LANES }
      masks bytes1
  let vectors ← setup.keys.vectors shape sid own
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) values
  let i1 := alloc.vec.Vec.len v2
  let c ← params.ERROR
  let noise ← glaze_lasting.draws.Draws.chain draws (Rust.toStr "er") 0#usize c i1
  let p ← inner.Vectors.impl.all vectors
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ p ]))
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) secret1
  let s3 := alloc.vec.Vec.deref v3
  let s4 ← inner.inner vectors s2 s3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) values
  let s6 := alloc.vec.Vec.deref v5
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) noise
  let s7 := alloc.vec.Vec.deref v6
  let sent ←
    samples.commit glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
      s5 s6 s7
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) values
  let i2 := alloc.vec.Vec.len v7
  let i3 ←
    samples.bytes glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus i2
  let listed := alloc.vec.Vec.with_capacity Std.U8 i3
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.samples
  let s8 := alloc.vec.Vec.deref v8
  ct.open_slice moulin_mpc.ring.int192.I192.Insts.CoreMarkerCopy s8
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.samples
  let s9 := alloc.vec.Vec.deref v9
  let listed1 ←
    samples.pack glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s9
      listed
  ok
    ({ secret := secret1, masks := masks1, values, rests := sent.rests, vectors
     }, listed1)

/-- [glaze_lasting_samples::setup::keys::put]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.put_loop0_loop0.body
  (x : Slice Std.I32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some l =>
    let i1 ← 4#usize * i
    let i2 ← i1 + l
    let i3 ← Slice.index_usize x i2
    let i4 ← setup.keys.HALF
    let i5 ← lift (core.num.I32.wrapping_add i3 i4)
    let i6 ← lift (IScalar.hcast .U64 i5)
    let i7 ← setup.keys.HALF
    let i8 ← lift (IScalar.hcast .U64 i7)
    let i9 ← 2#u64 * i8
    let i10 ← i9 - 1#u64
    let i11 ← lift (i6 &&& i10)
    let i12 ← lift (UScalar.cast .U32 l)
    let i13 ← params.DIFFERENCE_BITS * i12
    let i14 ← i11 <<< i13
    let word1 ← lift (word ||| i14)
    ok (cont (iter1, word1))

/-- [glaze_lasting_samples::setup::keys::put]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.put_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32) (i : Std.Usize)
  (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => setup.keys.put_loop0_loop0.body x i iter1 word1)
    (iter, word)

/-- [glaze_lasting_samples::setup::keys::put]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.put_loop0.body
  (x : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let word ←
      setup.keys.put_loop0_loop0 { start := 0#usize, «end» := 4#usize } x i
        0#u64
    let a ← lift (core.num.U64.to_le_bytes word)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 7#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::keys::put]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.put_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => setup.keys.put_loop0.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::keys::put]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.put
  (x : Slice Std.I32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  let i1 ← i / 4#usize
  setup.keys.put_loop0 { start := 0#usize, «end» := i1 } x out

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::commit]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.Own.commit_loop0.body
  (sid : Array Std.U8 64#usize) (strings : Slice Std.U8) (own : Std.Usize)
  (h : Std.Usize) (depths : Array Std.Usize 2#usize)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← 64#usize * first
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) strings
        { start := i }
    let i1 ← Array.index_usize depths t
    let i2 ← params.COLUMNS * i1
    let both ← glaze_lasting.setup.transfers.twins s i2
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) both
    let i3 := alloc.vec.Vec.len v
    let first1 ← first + i3
    let i4 ← Array.index_usize setup.keys.USES t
    let names ← glaze_lasting.trees.Names.new sid own h i4
    let i5 ← Array.index_usize depths t
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        roots
    let i6 ← params.COLUMNS * t
    let i7 ← t + 1#usize
    let i8 ← params.COLUMNS * i7
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 32#usize)) v1 { start := i6, «end» := i8 }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) both
    let s2 := alloc.vec.Vec.deref v2
    let z ← glaze_lasting.trees.grow names i5 s1 s2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s3 := alloc.vec.Vec.deref v3
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
    ok (cont (iter1, out1, first1))

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::commit]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.Own.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (strings : Slice Std.U8) (out : alloc.vec.Vec Std.U8) (own : Std.Usize)
  (h : Std.Usize) (depths : Array Std.Usize 2#usize) (first : Std.Usize)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, first1) => setup.keys.Own.commit_loop0.body sid strings
      own h depths roots iter1 out1 first1)
    (iter, out, first)

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::commit]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.Own.commit_loop1.body
  (self : setup.keys.Own) (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (sid : Array Std.U8 64#usize) (own : Std.Usize) (h : Std.Usize)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (trees : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (masks : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    Std.U32) (setup.keys.Own × (alloc.vec.Vec Std.U8) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, trees, masks, «over»))
  | some x =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        roots
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v x
    let sums ←
      setup.keys.grown { form := f, threshold := i, parties := i1 } sid
        (Array.make 2#usize [ own, h ]) x a
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) self.secret
    let s := alloc.vec.Vec.deref v1
    let s1 ← Array.index_usize sums 0#usize
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s1.long
    let s2 := alloc.vec.Vec.deref v2
    let moved ← setup.keys.differences s s2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) moved
    let s3 := alloc.vec.Vec.deref v3
    let i2 ← setup.keys.passing s3 params.DIFFERENCE_BITS
    let over1 ← lift («over» ||| i2)
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) moved
    let s4 := alloc.vec.Vec.deref v4
    let out1 ← setup.keys.put s4 out
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.masks
    let s5 := alloc.vec.Vec.deref v5
    let s6 ← Array.index_usize sums 0#usize
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s6.masks
    let s7 := alloc.vec.Vec.deref v6
    let s8 ← setup.keys.less s5 s7
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s8
    let s9 := alloc.vec.Vec.deref v7
    let out2 ← wide.pack s9 out1
    let s10 ← Array.index_usize sums 1#usize
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s10.long
    let s11 := alloc.vec.Vec.deref v8
    let trees1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        I32.Insts.ZeroizeDefaultIsZeroes trees s11
    let s12 ← Array.index_usize sums 1#usize
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s12.masks
    let s13 := alloc.vec.Vec.deref v9
    let masks1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes masks s13
    ok (cont (iter1, out2, trees1, masks1, over1))

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::commit]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.Own.commit_loop1
  (iter : core.ops.range.Range Std.Usize) (self : setup.keys.Own)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (sid : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) (own : Std.Usize)
  (h : Std.Usize)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (trees : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (masks : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) («over» : Std.U32) :
  Result (setup.keys.Own × (alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I32)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)) × Std.U32)
  := do
  loop
    (fun (iter1, out1, trees1, masks1, over1) =>
      setup.keys.Own.commit_loop1.body self f i i1 sid own h roots iter1 out1
      trees1 masks1 over1)
    (iter, out, trees, masks, «over»)

/-- [glaze_lasting_samples::setup::keys::{glaze_lasting_samples::setup::keys::Own}::commit]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.Own.commit
  (self : setup.keys.Own) (shape : setup.shape.Shape)
  (sid : Array Std.U8 64#usize) (draws : glaze_lasting.draws.Draws)
  (a : Array Std.Usize 2#usize) (strings : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (setup.keys.Side × samples.Counters)
    glaze_lasting.error.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let own ← Array.index_usize a 0#usize
  let h ← Array.index_usize a 1#usize
  let n ← params.Form.long shape.form
  let depths ← params.Form.impl.depths shape.form
  let i ← 64#usize * params.COLUMNS
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let bytes ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← glaze_lasting.draws.Draws.bytes draws (Rust.toStr "root") h s
  let v2 := deref_mut_back1 s1
  let bytes1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let s2 := alloc.vec.Vec.deref v3
  let i1 ← 2#usize * params.COLUMNS
  let roots ← setup.keys.nodes s2 i1
  let out1 ←
    setup.keys.Own.commit_loop0 { start := 0#usize, «end» := 2#usize } sid
      strings out own h depths 0#usize roots
  let i2 ← 2#usize * params.COLUMNS
  let i3 ← i2 * n
  let v4 := alloc.vec.Vec.with_capacity Std.I32 i3
  let trees ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v4
  let i4 ← 2#usize * params.COLUMNS
  let i5 ← i4 * params.OWN_LANES
  let v5 := alloc.vec.Vec.with_capacity moulin_mpc.ring.int192.I192 i5
  let masks ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v5
  let i6 ← 2#usize * params.COLUMNS
  let (self1, out2, trees1, masks1, «over») ←
    setup.keys.Own.commit_loop1 { start := 0#usize, «end» := i6 } self
      shape.form shape.threshold shape.parties sid out1 own h roots trees masks
      0#u32
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) trees1
  let s3 := alloc.vec.Vec.deref v6
  let long ← setup.keys.by_column shape s3
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) long
  let s4 := alloc.vec.Vec.deref v7
  let i7 ← setup.keys.passing s4 params.LONG_BITS
  let i8 ← lift («over» ||| i7)
  let r ←
    glaze_lasting.error.check glaze_lasting.error.Abort.Nobody (i8 = 0#u32)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) long
    let s5 := alloc.vec.Vec.deref v8
    let p ← inner.Vectors.impl.all self1.vectors
    let s6 ← lift (Array.to_slice (Array.make 1#usize [ p ]))
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self1.rests
    let s7 := alloc.vec.Vec.deref v9
    let (counters, table) ←
      samples.tags glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
        s5 self1.vectors s6 s7 draws (Rust.toStr "dt") h
    ok (core.result.Result.Ok
      ({ trees := trees1, masks := masks1, long, table }, counters), out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (setup.keys.Side × samples.Counters) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, out2)

/-- [glaze_lasting_samples::setup::keys::add]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.add_loop0_loop0.body
  (bytes : Slice Std.U8) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some b =>
    let i1 ← 7#usize * i
    let i2 ← i1 + b
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← 8#usize * b
    let i6 ← i4 <<< i5
    let word1 ← lift (word ||| i6)
    ok (cont (iter1, word1))

/-- [glaze_lasting_samples::setup::keys::add]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (i : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => setup.keys.add_loop0_loop0.body bytes i iter1 word1)
    (iter, word)

/-- [glaze_lasting_samples::setup::keys::add]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.add_loop0_loop1.body
  (factor : Std.I32) (i : Std.Usize) (word : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I32))
    (Slice Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let i1 ← lift (UScalar.cast .U32 l)
    let i2 ← params.DIFFERENCE_BITS * i1
    let i3 ← word >>> i2
    let i4 ← setup.keys.HALF
    let i5 ← lift (IScalar.hcast .U64 i4)
    let i6 ← 2#u64 * i5
    let i7 ← i6 - 1#u64
    let i8 ← lift (i3 &&& i7)
    let i9 ← lift (UScalar.hcast .I32 i8)
    let i10 ← setup.keys.HALF
    let difference ← i9 - i10
    let i11 ← 4#usize * i
    let i12 ← i11 + l
    let i13 ← Slice.index_usize x i12
    let i14 ← lift (core.num.I32.wrapping_mul factor difference)
    let i15 ← lift (core.num.I32.wrapping_add i13 i14)
    let i16 ← 4#usize * i
    let i17 ← i16 + l
    let s ← Slice.update x i17 i15
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::setup::keys::add]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.add_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (factor : Std.I32)
  (x : Slice Std.I32) (i : Std.Usize) (word : Std.U64) :
  Result (Slice Std.I32)
  := do
  loop
    (fun (iter1, x1) => setup.keys.add_loop0_loop1.body factor i word iter1 x1)
    (iter, x)

/-- [glaze_lasting_samples::setup::keys::add]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.add_loop0.body
  (bytes : Slice Std.U8) (factor : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I32))
    (Slice Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let word ←
      setup.keys.add_loop0_loop0 { start := 0#usize, «end» := 7#usize } bytes i
        0#u64
    let x1 ←
      setup.keys.add_loop0_loop1 { start := 0#usize, «end» := 4#usize } factor
        x i word
    ok (cont (iter1, x1))

/-- [glaze_lasting_samples::setup::keys::add]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.add_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (factor : Std.I32) (x : Slice Std.I32) :
  Result (Slice Std.I32)
  := do
  loop
    (fun (iter1, x1) => setup.keys.add_loop0.body bytes factor iter1 x1)
    (iter, x)

/-- [glaze_lasting_samples::setup::keys::add]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.add
  (bytes : Slice Std.U8) (factor : Std.I32) (x : Slice Std.I32) :
  Result (Slice Std.I32)
  := do
  let i := Slice.len x
  let i1 ← i / 4#usize
  setup.keys.add_loop0 { start := 0#usize, «end» := i1 } bytes factor x

/-- [glaze_lasting_samples::setup::keys::hold]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.hold_loop0.body
  (message : Slice Std.U8) (cut : Std.Usize) (each : Std.Usize)
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (moves : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    Std.U64) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (moves, off))
  | some x =>
    let i ← x / params.OWN_LANES
    let i1 ← each * i
    let i2 ← start + i1
    let i3 ← i2 + cut
    let i4 ← x % params.OWN_LANES
    let i5 ← wide.BYTES * i4
    let «at» ← i3 + i5
    let i6 ← «at» + wide.BYTES
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := «at», «end» := i6 }
    let i7 ← wide.number s
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) moves
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v x
    let v1 := index_mut_back i7
    let moves1 := deref_mut_back v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) moves1
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v2 x
    let i9 ← wide.Q2
    let i10 ← moulin_mpc.ring.int192.I192.less i8 i9
    let i11 ← lift (~~~ i10)
    let off1 ← lift (off ||| i11)
    ok (cont (iter1, moves1, off1))

/-- [glaze_lasting_samples::setup::keys::hold]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.hold_loop0
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (cut : Std.Usize) (each : Std.Usize) (start : Std.Usize)
  (moves : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (off : Std.U64) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)) × Std.U64)
  := do
  loop
    (fun (iter1, moves1, off1) => setup.keys.hold_loop0.body message cut each
      start iter1 moves1 off1)
    (iter, moves, off)

/-- [glaze_lasting_samples::setup::keys::hold]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.hold_loop1.body
  (sid : Array Std.U8 64#usize) (choices : Slice Std.U8)
  (strings : Slice Std.U8) (message : Slice Std.U8) (j : Std.Usize)
  (own : Std.Usize) (depths : Array Std.Usize 2#usize)
  (sizes : Array Std.Usize 2#usize) (iter : core.ops.range.Range Std.Usize)
  (off : Std.U64) (held : alloc.vec.Vec glaze_lasting.trees.Punctured)
  (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec glaze_lasting.trees.Punctured) × Std.Usize) (Std.U64 ×
    (alloc.vec.Vec glaze_lasting.trees.Punctured)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (off, held))
  | some t =>
    let i ← Array.index_usize depths t
    let count ← params.COLUMNS * i
    let i1 ← Array.index_usize sizes 0#usize
    let «at» ← t * i1
    let i2 ← 32#usize * first
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) strings
        { start := i2 }
    let nodes ← setup.keys.nodes s count
    let i3 ← Array.index_usize setup.keys.USES t
    let names ← glaze_lasting.trees.Names.new sid j own i3
    let i4 ← first + count
    let picked ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) choices { start := first, «end» := i4 }
    let i5 ← Array.index_usize depths t
    let i6 ← Array.index_usize sizes t
    let i7 ← «at» + i6
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := «at», «end» := i7 }
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        nodes
    let s2 := alloc.vec.Vec.deref v
    let (paths, failed) ← glaze_lasting.trees.puncture names i5 s1 picked s2
    let off1 ← lift (off ||| failed)
    let first1 ← first + count
    let held1 ← alloc.vec.Vec.push held paths
    ok (cont (iter1, off1, held1, first1))

/-- [glaze_lasting_samples::setup::keys::hold]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.hold_loop1
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (choices : Slice Std.U8) (strings : Slice Std.U8) (message : Slice Std.U8)
  (j : Std.Usize) (own : Std.Usize) (depths : Array Std.Usize 2#usize)
  (sizes : Array Std.Usize 2#usize) (off : Std.U64)
  (held : alloc.vec.Vec glaze_lasting.trees.Punctured) (first : Std.Usize) :
  Result (Std.U64 × (alloc.vec.Vec glaze_lasting.trees.Punctured))
  := do
  loop
    (fun (iter1, off1, held1, first1) => setup.keys.hold_loop1.body sid choices
      strings message j own depths sizes iter1 off1 held1 first1)
    (iter, off, held, first)

/-- [glaze_lasting_samples::setup::keys::hold]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.keys.hold_loop2.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (sid : Array Std.U8 64#usize) (message : Slice Std.U8) (j : Std.Usize)
  (own : Std.Usize) (cut : Std.Usize) (each : Std.Usize) (start : Std.Usize)
  (moves : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192))
  (held : alloc.vec.Vec glaze_lasting.trees.Punctured)
  (iter : core.ops.range.Range Std.Usize)
  (trees : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (missing : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (masks : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (trees, missing, masks))
  | some x =>
    let t ← x / params.COLUMNS
    let i2 ← each * x
    let «at» ← start + i2
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.trees.Punctured) held t
    let sums ←
      setup.keys.known { form := f, threshold := i, parties := i1 } sid
        (Array.make 2#usize [ j, own ]) x p
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.trees.Punctured) held t
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) p1.digits
    let i3 ← x % params.COLUMNS
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v i3
    let i5 ← lift (UScalar.hcast .I32 i4)
    let i6 ← setup.keys.offset { form := f, threshold := i, parties := i1 } t
    let i7 ← lift (core.num.I32.wrapping_sub i5 i6)
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) missing
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        v1 x
    let i8 ← «at» + cut
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := «at», «end» := i8 }
    let v2 := index_mut_back i7
    let missing1 := deref_mut_back v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) missing1
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v3 x
    let (s1, index_mut_back1) ← Array.index_mut_usize sums 0#usize
    let (v4, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s1.long
    let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v4)
    let s3 ← setup.keys.add s i9 s2
    let v5 := deref_mut_back2 s3
    let s4 := deref_mut_back1 v5
    let sums1 := index_mut_back1 { s1 with long := s4 }
    let s5 ← Array.index_usize sums1 0#usize
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s5.long
    let s6 := alloc.vec.Vec.deref v6
    let trees1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        I32.Insts.ZeroizeDefaultIsZeroes trees s6
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) moves
    let i10 ← params.OWN_LANES * x
    let i11 ← x + 1#usize
    let i12 ← params.OWN_LANES * i11
    let part ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_mpc.ring.int192.I192) v7 { start := i10, «end» := i12 }
    let s7 ← Array.index_usize sums1 0#usize
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s7.masks
    let s8 := alloc.vec.Vec.deref v8
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) missing1
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v9 x
    let s9 ← setup.keys.more s8 part i13
    let v10 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s9
    let s10 := alloc.vec.Vec.deref v10
    let masks1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes masks s10
    ok (cont (iter1, trees1, missing1, masks1))

/-- [glaze_lasting_samples::setup::keys::hold]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.keys.hold_loop2
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (sid : Array Std.U8 64#usize) (message : Slice Std.U8)
  (j : Std.Usize) (own : Std.Usize) (cut : Std.Usize) (each : Std.Usize)
  (start : Std.Usize)
  (moves : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192))
  (held : alloc.vec.Vec glaze_lasting.trees.Punctured)
  (trees : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (missing : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (masks : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  loop
    (fun (iter1, trees1, missing1, masks1) => setup.keys.hold_loop2.body f i i1
      sid message j own cut each start moves held iter1 trees1 missing1 masks1)
    (iter, trees, missing, masks)

/-- [glaze_lasting_samples::setup::keys::hold]:
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
def _root_.glaze_lasting_samples.setup.keys.hold
  (shape : setup.shape.Shape) (sid : Array Std.U8 64#usize)
  (a : Array Std.Usize 2#usize) (choices : Slice Std.U8)
  (strings : Slice Std.U8) (message : Slice Std.U8) (listed : Slice Std.U8) :
  Result (core.result.Result setup.keys.Held glaze_lasting.error.Abort)
  := do
  let j ← Array.index_usize a 0#usize
  let own ← Array.index_usize a 1#usize
  let n ← params.Form.long shape.form
  let depths ← params.Form.impl.depths shape.form
  let sizes ← setup.shape.Shape.trees shape
  let cut ← setup.shape.Shape.differences shape
  let i ← params.OWN_LANES * wide.BYTES
  let each ← cut + i
  let i1 ← Array.index_usize sizes 0#usize
  let i2 ← Array.index_usize sizes 1#usize
  let start ← i1 + i2
  let i3 ← setup.shape.Shape.keys shape
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
      { start := i3 }
  ct.open_slice core.marker.CopyU8 s
  let i4 ← setup.shape.Shape.keys shape
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
      { start := i4 }
  let i5 ← setup.shape.Shape.places shape
  let o ← samples.Counters.read s1 i5
  let r ← core.option.Option.ok_or o glaze_lasting.error.Abort.Form
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i6 ← setup.shape.Shape.places shape
    let o1 ←
      samples.unpack glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
        listed i6
    let r1 ← core.option.Option.ok_or o1 glaze_lasting.error.Abort.Form
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i7 ← 2#usize * params.COLUMNS
      let i8 ← i7 * params.OWN_LANES
      let v ←
        alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
          moulin_mpc.ring.int192.I192.ZERO i8
      let moves ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) moves
      let i9 := alloc.vec.Vec.len v1
      let (moves1, off) ←
        setup.keys.hold_loop0 { start := 0#usize, «end» := i9 } message cut
          each start moves 0#u64
      let i10 ← core.hint.black_box off
      let r2 ←
        glaze_lasting.error.check glaze_lasting.error.Abort.Form (i10 = 0#u64)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let held :=
          alloc.vec.Vec.with_capacity glaze_lasting.trees.Punctured 2#usize
        let (off1, held1) ←
          setup.keys.hold_loop1 { start := 0#usize, «end» := 2#usize } sid
            choices strings message j own depths sizes off held 0#usize
        let r3 ←
          glaze_lasting.error.check glaze_lasting.error.Abort.Transfer (off1 =
            0#u64)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i11 ← 2#usize * params.COLUMNS
          let i12 ← i11 * n
          let v2 := alloc.vec.Vec.with_capacity Std.I32 i12
          let trees ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I32.Insts.ZeroizeDefaultIsZeroes) v2
          let i13 ← 2#usize * params.COLUMNS
          let v3 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i13
          let missing ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I32.Insts.ZeroizeDefaultIsZeroes) v3
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) moves1
          let i14 := alloc.vec.Vec.len v4
          let v5 := alloc.vec.Vec.with_capacity moulin_mpc.ring.int192.I192 i14
          let masks ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v5
          let i15 ← 2#usize * params.COLUMNS
          let (trees1, missing1, masks1) ←
            setup.keys.hold_loop2 { start := 0#usize, «end» := i15 } 
              shape.form shape.threshold shape.parties sid message j own cut
              each start moves1 held1 trees missing masks
          let v6 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I32.Insts.ZeroizeDefaultIsZeroes) trees1
          let s2 := alloc.vec.Vec.deref v6
          let long ← setup.keys.by_column shape s2
          let v7 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I32.Insts.ZeroizeDefaultIsZeroes) missing1
          let s3 := alloc.vec.Vec.deref v7
          let digits ← setup.keys.by_column shape s3
          let v8 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I32.Insts.ZeroizeDefaultIsZeroes) long
          let s4 := alloc.vec.Vec.deref v8
          let i16 ← setup.keys.passing s4 params.LONG_BITS
          let r4 ←
            glaze_lasting.error.check glaze_lasting.error.Abort.Column (i16 =
              0#u32)
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let «public» ← setup.keys.vectors shape sid j
            let v9 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                I32.Insts.ZeroizeDefaultIsZeroes) digits
            let s5 := alloc.vec.Vec.deref v9
            let v10 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                I32.Insts.ZeroizeDefaultIsZeroes) long
            let s6 := alloc.vec.Vec.deref v10
            let p ← inner.Vectors.impl.all «public»
            let s7 ← lift (Array.to_slice (Array.make 1#usize [ p ]))
            let s8 := alloc.vec.Vec.deref val1
            let table ←
              samples.keys
                glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s5
                s6 «public» s7 s8 val
            ok (core.result.Result.Ok
              {
                missing := missing1,
                digits,
                keys := { trees := trees1, masks := masks1, long, table }
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              setup.keys.Held (core.convert.FromSame glaze_lasting.error.Abort)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            setup.keys.Held (core.convert.FromSame glaze_lasting.error.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          setup.keys.Held (core.convert.FromSame glaze_lasting.error.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.keys.Held (core.convert.FromSame glaze_lasting.error.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      setup.keys.Held (core.convert.FromSame glaze_lasting.error.Abort)
      residual

end glaze_lasting_samples
