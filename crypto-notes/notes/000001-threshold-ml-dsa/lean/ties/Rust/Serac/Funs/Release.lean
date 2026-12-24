-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Deposits
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.Sign
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::release::add_last]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.add_last_loop0.body
  (message : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize message i1
    let i3 ← Slice.index_usize last i
    let i4 ← lift (i3 ^^^ i2)
    let s ← Slice.update last i i4
    ok (cont (iter1, s))

/-- [serac::release::add_last]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.add_last_loop0
  (iter : core.ops.range.Range Std.Usize) (last : Slice Std.U8)
  (message : Slice Std.U8) («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, last1) => release.add_last_loop0.body message «at» iter1
      last1)
    (iter, last)

/-- [serac::release::add_last]: loop body 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.add_last_loop1.body
  (sent : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let i ← Slice.index_usize z l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sent
        l
    let i2 ← mldsa.ring.add i i1
    let s ← Slice.update z l i2
    ok (cont (iter1, s))

/-- [serac::release::add_last]: loop 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.add_last_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U32)
  (sent : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, z1) => release.add_last_loop1.body sent iter1 z1)
    (iter, z)

/-- [serac::release::add_last]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.add_last
  (last : Slice Std.U8) (z : Slice Std.U32) (message : Slice Std.U8)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U8) × (Slice
    Std.U32))
  := do
  let i := Slice.len last
  let i1 ← «at» + i
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
      { start := i1 }
  let r ← seed_engine.wire.take_residues s profile.NONCE
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := Slice.len last
    let last1 ←
      release.add_last_loop0 { start := 0#usize, «end» := i2 } last message
        «at»
    let z1 ←
      release.add_last_loop1 { start := 0#usize, «end» := profile.NONCE } z val
    ok (core.result.Result.Ok (), last1, z1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, last, z)

/-- [serac::release::add_first]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.add_first
  (sums : (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six))
  (part : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (seed_engine.k.K ×
    seed_engine.fq.F × seed_engine.prime.Six))
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) part { start := 32#usize, «end» := 64#usize }
  let r ← seed_engine.wire.take_f s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
        { start := 64#usize }
    let r1 ← seed_engine.prime.Six.decode s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (k, f, s2) := sums
      let k1 ← seed_engine.k.K.decode part
      let k2 ← seed_engine.k.K.plus k k1
      let f1 ← seed_engine.fq.F.plus f val
      let s3 ← seed_engine.prime.Six.plus s2 val1
      ok (core.result.Result.Ok (), (k2, f1, s3))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, sums)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sums)

/-- [serac::release::first]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.first_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (seed_engine.k.K ×
    seed_engine.fq.F × seed_engine.prime.Six) × Bool) ((seed_engine.k.K ×
    seed_engine.fq.F × seed_engine.prime.Six) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let i1 ← view.FIRST
    let i2 ← i1 * i
    let i3 ← i + 1#usize
    let i4 ← view.FIRST
    let i5 ← i4 * i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i2, «end» := i5 }
    let (r, sums1) ← release.add_first sums s
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, sums1, good && b))

/-- [serac::release::first]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.first_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (sums : (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six))
  (good : Bool) :
  Result ((seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => release.first_loop.body messages i iter1
      sums1 good1)
    (iter, sums, good)

/-- [serac::release::first]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.first
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (i : Std.Usize)
  :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let s ← seed_engine.prime.Six.Insts.CoreDefaultDefault.default
  let (sums, good) ←
    release.first_loop { start := 0#usize, «end» := count } messages i
      (seed_engine.k.K.ZERO, seed_engine.fq.F.ZERO, s) true
  let i1 ← view.FIRST
  let i2 ← i1 + 32#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let (k, f, s1) := sums
  let out1 ← seed_engine.k.K.encode k out
  let out2 ← seed_engine.wire.put_f out1 f
  let out3 ← seed_engine.prime.Six.encode s1 out2
  if good
  then ok (core.result.Result.Ok out3)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::release::wrap]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.wrap_loop.body
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pad
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← Slice.index_usize bytes i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update bytes i i3
    ok (cont (iter1, s))

/-- [serac::release::wrap]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.wrap_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => release.wrap_loop.body pad iter1 bytes1)
    (iter, bytes)

/-- [serac::release::wrap]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.wrap
  (limits : view.Limits) (view1 : Array Std.U8 64#usize) (keeper : Std.Usize)
  (keys : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len bytes
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← lift (Array.to_slice view1)
  let i1 ← lift (UScalar.cast .U8 keeper)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, keys ]))
  let s3 ← seed_engine.hash.oracle (Rust.toStr "serac/wrap") s2
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  let i2 ← rule.WRAP
  let b ← view.Limits.holds limits i2
  let (pad1, i3) ←
    if b
    then
      let i4 := Slice.len bytes
      let v2 := deref_mut_back1 s5
      let pad2 := deref_mut_back v2
      ok (pad2, i4)
    else
      let v2 := deref_mut_back1 s5
      let pad2 := deref_mut_back v2
      ok (pad2, 0#usize)
  release.wrap_loop { start := 0#usize, «end» := i3 } bytes pad1

/-- [serac::release::wraps]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.wraps_loop.body
  (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (f : nunatak_cores.profile.Form) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.Usize 4#usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (b : Bool) (b1 : Bool)
  (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i11 : Std.U64) (o : Option (Array Std.U8 64#usize))
  (view1 : Array Std.U8 64#usize) (all : Slice Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (last : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × Bool) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (keys, last, good))
  | some i12 =>
    let i13 := Slice.len all
    let r ← release.first messages i13 i12
    match r with
    | core.result.Result.Ok bytes =>
      let i14 ← Slice.index_usize all i12
      let s := alloc.vec.Vec.deref bytes
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
      let s2 ←
        release.wrap
          {
            profile :=
              {
                kind := k,
                t := i,
                scale := i1,
                cores :=
                  {
                    form := f,
                    n := i2,
                    f := i3,
                    stages := i4,
                    nonce_digits := i5,
                    block_digits := i6,
                    middle := i7,
                    cell_bits := i8,
                    masks := a,
                    slots := i9,
                    approvers := i10,
                    sealed := b
                  },
                sealed := b1
              },
            window := v,
            slots := v1,
            without := i11,
            kid := o
          } view1 i14 s s1
      let keys1 ← alloc.vec.Vec.push keys bytes
      let last1 := deref_mut_back s2
      ok (cont (iter1, keys1, last1, good))
    | core.result.Result.Err _ => ok (cont (iter1, keys, last, false))

/-- [serac::release::wraps]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.wraps_loop
  (iter : core.ops.range.Range Std.Usize) (k : profile.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (f : nunatak_cores.profile.Form) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i9 : Std.Usize) (i10 : Std.Usize) (b : Bool) (b1 : Bool)
  (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i11 : Std.U64) (o : Option (Array Std.U8 64#usize))
  (view1 : Array Std.U8 64#usize) (all : Slice Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (last : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) ×
    Bool)
  := do
  loop
    (fun (iter1, keys1, last1, good1) => release.wraps_loop.body k i i1 f i2 i3
      i4 i5 i6 i7 i8 a i9 i10 b b1 v v1 i11 o view1 all messages iter1 keys1
      last1 good1)
    (iter, keys, last, good)

/-- [serac::release::wraps]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.wraps
  (limits : view.Limits) (view1 : Array Std.U8 64#usize)
  (all : Slice Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8)) seed_engine.Abort)
  := do
  let count ← limits.profile.cores.f + 1#usize
  let i ← 32#usize * count
  let last ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (keys, last1, good) ←
    release.wraps_loop { start := 0#usize, «end» := count } limits.profile.kind
      limits.profile.t limits.profile.scale limits.profile.cores.form
      limits.profile.cores.n limits.profile.cores.f limits.profile.cores.stages
      limits.profile.cores.nonce_digits limits.profile.cores.block_digits
      limits.profile.cores.middle limits.profile.cores.cell_bits
      limits.profile.cores.masks limits.profile.cores.slots
      limits.profile.cores.approvers limits.profile.cores.sealed
      limits.profile.sealed limits.window limits.slots limits.without
      limits.kid view1 all messages (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      last true
  if good
  then ok (core.result.Result.Ok (keys, last1))
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::release::lock]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.lock
  (view1 : Array Std.U8 64#usize) (keeper : Std.Usize) (keys : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice view1)
  let i ← lift (UScalar.cast .U8 keeper)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, keys ]))
  seed_engine.hash.oracle (Rust.toStr "serac/lock") s2

/-- [serac::release::open]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.open_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (last : alloc.vec.Vec Std.U8) (z : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U32)) (Bool × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, last, z))
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z)
    let v ← Slice.index_usize messages j
    let s2 := alloc.vec.Vec.deref v
    let i ← view.FIRST
    let i1 ← i * count
    let (r, s3, s4) ← release.add_last s s1 s2 i1
    let b ← core.result.Result.is_ok r
    let z1 := deref_mut_back1 s4
    let last1 := deref_mut_back s3
    ok (cont (iter1, good && b, last1, z1))

/-- [serac::release::open]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.open_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (good : Bool)
  (last : alloc.vec.Vec Std.U8) (z : alloc.vec.Vec Std.U32) :
  Result (Bool × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, good1, last1, z1) => release.open_loop0.body messages count
      iter1 good1 last1 z1)
    (iter, good, last, z)

/-- [serac::release::open]: loop body 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.open_loop1.body
  (view1 : Array Std.U8 64#usize) (all : alloc.vec.Vec Std.Usize)
  (last : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (z : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) keys i
    let i1 ← 32#usize * i
    let i2 ← i + 1#usize
    let i3 ← 32#usize * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        last { start := i1, «end» := i3 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let keys1 := index_mut_back v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) keys1 i
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← release.lock view1 i4 s2
    let (s4, _) ← sign.pad s1 s3 false
    let z1 := deref_mut_back s4
    ok (cont (iter1, keys1, z1))

/-- [serac::release::open]: loop 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.open_loop1
  (iter : core.ops.range.Range Std.Usize) (view1 : Array Std.U8 64#usize)
  (all : alloc.vec.Vec Std.Usize) (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (last : alloc.vec.Vec Std.U8) (z : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, keys1, z1) => release.open_loop1.body view1 all last iter1
      keys1 z1)
    (iter, keys, z)

/-- [serac::release::open]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.open
  (limits : view.Limits) (view1 : Array Std.U8 64#usize) (signers : Std.U32)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) seed_engine.Abort)
  := do
  let all ← seed_engine.program.members signers
  let count ← limits.profile.cores.f + 1#usize
  let s := alloc.vec.Vec.deref all
  let r ← release.wraps limits view1 s messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let z ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
    let (keys, last) := val
    let i := alloc.vec.Vec.len all
    let (good, last1, z1) ←
      release.open_loop0 { start := 0#usize, «end» := i } messages count true
        last z
    if good
    then
      let z2 ←
        release.open_loop1 { start := 0#usize, «end» := count } view1 all keys
          last1 z1
      ok (core.result.Result.Ok z2)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame seed_engine.Abort)
      residual

/-- [serac::release::put]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.put_loop.body
  (all : Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (last : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (last, out))
  | some i =>
    let (k, _, _, _) ← Slice.index_usize all i
    let out1 ← seed_engine.k.K.encode k out
    let (_, f, _, _) ← Slice.index_usize all i
    let out2 ← seed_engine.wire.put_f out1 f
    let (_, _, s, _) ← Slice.index_usize all i
    let out3 ← seed_engine.prime.Six.encode s out2
    let (_, _, _, k1) ← Slice.index_usize all i
    let last1 ← seed_engine.k.K.encode k1 last
    ok (cont (iter1, out3, last1))

/-- [serac::release::put]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.put_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K)) (out : alloc.vec.Vec Std.U8) (last : alloc.vec.Vec Std.U8)
  :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, last1) => release.put_loop.body all iter1 out1 last1)
    (iter, out, last)

/-- [serac::release::put]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.put
  (all : Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K)) (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len all
  let i1 ← 32#usize * i
  let last := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len all
  release.put_loop { start := 0#usize, «end» := i2 } all out last

/-- [serac::release::cover]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.cover
  (limits : view.Limits) (view1 : Array Std.U8 64#usize) (me : Std.Usize)
  (keys : Array seed_engine.program.Wire 3#usize)
  (drawn : seed_engine.draw.Outside) (last : Slice Std.U8) (z : Slice Std.U32)
  :
  Result ((Slice Std.U8) × (Slice Std.U32))
  := do
  let i ← view.FIRST
  let i1 ← i + 32#usize
  let own := alloc.vec.Vec.with_capacity Std.U8 i1
  let w ← Array.index_usize keys 0#usize
  let s ← seed_engine.draw.Outside.known_k drawn w
  let k ← Slice.index_usize s 0#usize
  let own1 ← seed_engine.k.K.encode k own
  let w1 ← Array.index_usize keys 1#usize
  let s1 ← seed_engine.draw.Outside.known_f drawn w1
  let f ← Slice.index_usize s1 0#usize
  let own2 ← seed_engine.wire.put_f own1 f
  let w2 ← Array.index_usize keys 2#usize
  let s2 ← seed_engine.draw.Outside.known_p drawn w2
  let s3 ← seed_engine.prime.Six.of s2
  let own3 ← seed_engine.prime.Six.encode s3 own2
  let s4 := alloc.vec.Vec.deref own3
  let last1 ← release.wrap limits view1 me s4 last
  let w3 ← Array.index_usize keys 0#usize
  let s5 ← seed_engine.draw.Outside.known_k drawn w3
  let k1 ← Slice.index_usize s5 1#usize
  let own4 ← seed_engine.k.K.encode k1 own3
  let s6 := alloc.vec.Vec.deref own4
  let s7 ← release.lock view1 me s6
  let (z1, _) ← sign.pad z s7 true
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) own4
  ok (last1, z1)

/-- [serac::release::padded]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.padded
  (x : (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K))
  (pad : (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K)) (add : Bool) :
  Result (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K)
  := do
  let (k, s, k1, k2, s1, k3, second) ←
    if add
    then
      do
      let (k4, f, s2, k5) := x
      let (k6, f1, s3, k7) := pad
      let second1 ← seed_engine.fq.F.plus f f1
      ok (k4, s2, k5, k6, s3, k7, second1)
    else
      do
      let (k4, f, s2, k5) := x
      let (k6, f1, s3, k7) := pad
      let second1 ← seed_engine.fq.F.minus f f1
      ok (k4, s2, k5, k6, s3, k7, second1)
  let third ←
    if add
    then seed_engine.prime.Six.plus s s1
    else seed_engine.prime.Six.minus s s1
  let k4 ← seed_engine.k.K.plus k k2
  let k5 ← seed_engine.k.K.plus k1 k3
  ok (k4, second, third, k5)

/-- [serac::release::pad]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.pad_loop.body
  (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (all : Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K)) (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K)) × mldsa.keccak.Stream) ((Slice (seed_engine.k.K ×
    seed_engine.fq.F × seed_engine.prime.Six × seed_engine.k.K)) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, s))
  | some i =>
    let (k, s1) ← seed_engine.k.K.draw s
    let (f, s2) ← seed_engine.fq.F.draw s1
    let (s3, s4) ← seed_engine.prime.Six.draw s2
    let (k1, s5) ← seed_engine.k.K.draw s4
    let t ← Slice.index_usize all i
    let t1 ← release.padded t (k, f, s3, k1) add
    let s6 ← Slice.update all i t1
    ok (cont (iter1, s6, s5))

/-- [serac::release::pad]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.pad_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K)) (s : mldsa.keccak.Stream) (add : Bool) :
  Result ((Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K)) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, all1, s1) => release.pad_loop.body add iter1 all1 s1)
    (iter, all, s)

/-- [serac::release::pad]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.pad
  (all : Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
  seed_engine.k.K)) (s : mldsa.keccak.Stream) (add : Bool) :
  Result ((Slice (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K)) × mldsa.keccak.Stream)
  := do
  let i := Slice.len all
  release.pad_loop { start := 0#usize, «end» := i } all s add

/-- [serac::release::terms]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.terms_loop.body
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (drawn : seed_engine.draw.Outside) (v1 : alloc.vec.Vec seed_engine.k.K)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (first : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some s =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v s
    let s1 ← seed_engine.draw.Outside.k drawn w
    let k ← Slice.index_usize s1 b
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v1 s
    let k2 ← seed_engine.k.K.times k k1
    let first1 ← seed_engine.k.K.plus first k2
    ok (cont (iter1, first1))

/-- [serac::release::terms]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.terms_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (drawn : seed_engine.draw.Outside) (v1 : alloc.vec.Vec seed_engine.k.K)
  (b : Std.Usize) (first : seed_engine.k.K) :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, first1) => release.terms_loop.body v drawn v1 b iter1 first1)
    (iter, first)

/-- [serac::release::terms]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.terms
  («from» : release.Sources) (drawn : seed_engine.draw.Outside)
  (x : release.Wires) (i : Std.Usize) (b : Std.Usize)
  (weight : (seed_engine.k.K × Std.U32 × Std.U64)) :
  Result (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K)
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      seed_engine.program.Wire 3#usize)) «from».keys i
  let w ← Array.index_usize a 0#usize
  let own ← seed_engine.draw.Outside.k drawn w
  let i1 := alloc.vec.Vec.len x.top
  let first ←
    release.terms_loop { start := 0#usize, «end» := i1 } «from».top drawn 
      x.top b seed_engine.k.K.ZERO
  let w1 ← Array.index_usize «from».blinds 0#usize
  let s ← seed_engine.draw.Outside.f drawn w1
  let f ← Slice.index_usize s b
  let f1 ← seed_engine.fq.F.times f x.low
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      seed_engine.program.Wire 3#usize)) «from».keys i
  let w2 ← Array.index_usize a1 1#usize
  let s1 ← seed_engine.draw.Outside.f drawn w2
  let f2 ← Slice.index_usize s1 0#usize
  let second ← seed_engine.fq.F.plus f1 f2
  let w3 ← Array.index_usize «from».blinds 1#usize
  let s2 ← seed_engine.draw.Outside.p drawn w3
  let i2 ← 6#usize * b
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s2
      { start := i2 }
  let s4 ← seed_engine.prime.Six.of s3
  let s5 ← seed_engine.prime.Six.scale s4 x.gap
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      seed_engine.program.Wire 3#usize)) «from».keys i
  let w4 ← Array.index_usize a2 2#usize
  let s6 ← seed_engine.draw.Outside.p drawn w4
  let s7 ← seed_engine.prime.Six.of s6
  let third ← seed_engine.prime.Six.plus s5 s7
  let w5 ← Array.index_usize «from».blinds 2#usize
  let s8 ← seed_engine.draw.Outside.k drawn w5
  let k ← Slice.index_usize s8 b
  let k1 ← seed_engine.k.K.times k x.test
  let k2 ← Slice.index_usize own 1#usize
  let (k3, i3, i4) := weight
  let k4 ← seed_engine.k.K.times k2 k3
  let last ← seed_engine.k.K.plus k1 k4
  let k5 ← Slice.index_usize own 0#usize
  let k6 ← seed_engine.k.K.times k5 k3
  let k7 ← seed_engine.k.K.plus first k6
  let f3 ← seed_engine.fq.F.scale second i3
  let s9 ← seed_engine.prime.Six.scale third i4
  ok (k7, f3, s9, last)

/-- [serac::release::group]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.group_loop.body
  (rest : Slice Std.U32) (low : Slice Std.U32) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← 11#usize * g
    let i2 ← i1 + i
    let i3 ← Slice.index_usize rest i2
    let i4 ← 11#usize * g
    let i5 ← i4 + i
    let i6 ← Slice.index_usize low i5
    let i7 ← mldsa.ring.sub i3 i6
    let a ← Array.update x i i7
    ok (cont (iter1, a))

/-- [serac::release::group]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.group_loop
  (iter : core.ops.range.Range Std.Usize) (rest : Slice Std.U32)
  (low : Slice Std.U32) (g : Std.Usize) (x : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, x1) => release.group_loop.body rest low g iter1 x1)
    (iter, x)

/-- [serac::release::group]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.group
  (rest : Slice Std.U32) (low : Slice Std.U32) (g : Std.Usize) :
  Result seed_engine.fq.F
  := do
  let x := Array.repeat 11#usize 0#u32
  let i ← 11#usize * g
  let i1 ← i + 11#usize
  let i2 ←
    if i1 < profile.CORE
    then ok 11#usize
    else do
         let i3 ← 11#usize * g
         profile.CORE - i3
  let x1 ← release.group_loop { start := 0#usize, «end» := i2 } rest low g x
  ok x1

/-- [serac::release::on_top]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.on_top_loop0.body
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (all : Slice Std.U64) (m : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some b1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut part)
    let i9 ← b1 * count
    let i10 ←
      nunatak_cores.profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let i11 ← b1 * i10
    let s1 ← nunatak_cores.values.gather_bits s i9 all i11 m runs
    let part1 := deref_mut_back s1
    ok (cont (iter1, part1))

/-- [serac::release::on_top]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.on_top_loop0
  (iter : core.ops.range.Range Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (all : Slice Std.U64)
  (m : Std.Usize) (count : Std.Usize) (part : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, part1) => release.on_top_loop0.body f i i1 i2 i3 i4 i5 i6 a i7
      i8 b runs all m count iter1 part1)
    (iter, part)

/-- [serac::release::on_top]: loop body 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.on_top_loop1.body
  (z : Array seed_engine.k.K 8#usize) (m : Std.Usize) (len : Std.Usize)
  (part : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (sum : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    seed_engine.k.K) (mldsa.keccak.Stream × seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, sum))
  | some i =>
    let s1 := alloc.vec.Vec.deref part
    let i1 ← 4#usize * i
    let k ← seed_engine.k.pack z m s1 len i1
    let (k1, s2) ← seed_engine.k.K.draw s
    let k2 ← seed_engine.k.K.times k k1
    let sum1 ← seed_engine.k.K.plus sum k2
    ok (cont (iter1, s2, sum1))

/-- [serac::release::on_top]: loop 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.on_top_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (s : mldsa.keccak.Stream) (m : Std.Usize) (sum : seed_engine.k.K)
  (len : Std.Usize) (part : alloc.vec.Vec Std.U64) :
  Result (mldsa.keccak.Stream × seed_engine.k.K)
  := do
  loop
    (fun (iter1, s1, sum1) => release.on_top_loop1.body z m len part iter1 s1
      sum1)
    (iter, s, sum)

/-- [serac::release::on_top]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.on_top
  (c : nunatak_cores.profile.Profile) (z : Array seed_engine.k.K 8#usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (all : Slice Std.U64)
  (s : mldsa.keccak.Stream) :
  Result (seed_engine.k.K × mldsa.keccak.Stream)
  := do
  let s1 ← nunatak_cores.profile.Profile.small c
  let count ← nunatak_cores.values.count runs
  let i ← 4#usize * c.stages
  let i1 ← i * count
  let i2 ← core.num.Usize.div_ceil i1 256#usize
  let len ← 4#usize * i2
  let i3 ← s1.m * len
  let part ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let i4 ← 4#usize * c.stages
  let part1 ←
    release.on_top_loop0 { start := 0#usize, «end» := i4 } c.form c.n 
      c.f c.stages c.nonce_digits c.block_digits c.middle c.cell_bits 
      c.masks c.slots c.approvers c.sealed runs all s1.m count part
  let i5 ← len / 4#usize
  let (s2, sum) ←
    release.on_top_loop1 { start := 0#usize, «end» := i5 } z s s1.m
      seed_engine.k.K.ZERO len part1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) part1
  ok (sum, s2)

/-- [serac::release::differences]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.differences_loop0.body
  (attempt : attempts.Attempt) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← i * w
    let i2 ← i + 1#usize
    let i3 ← i2 * w
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) all { start := i1, «end» := i3 }
    let i4 ← i % 4#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) attempt.w i4
    let i5 ← i / 4#usize
    let i6 ← i5 * w
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v { start := i6 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := w }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s2
    let all1 := index_mut_back s3
    ok (cont (iter1, all1))

/-- [serac::release::differences]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.differences_loop0
  (iter : core.ops.range.Range Std.Usize) (attempt : attempts.Attempt)
  (w : Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => release.differences_loop0.body attempt w iter1 all1)
    (iter, all)

/-- [serac::release::differences]: loop body 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.differences_loop1.body
  (view1 : view.View) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        view1.top i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        all i
    let i3 ← lift (i2 ^^^ i1)
    let all1 := index_mut_back i3
    ok (cont (iter1, all1))

/-- [serac::release::differences]: loop 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.differences_loop1
  (iter : core.ops.range.Range Std.Usize) (view1 : view.View)
  (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => release.differences_loop1.body view1 iter1 all1)
    (iter, all)

/-- [serac::release::differences]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.differences
  (m : Std.Usize) (view1 : view.View) (attempt : attempts.Attempt) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let w ← profile.CORE / 64#usize
  let i ← m * 4#usize
  let i1 ← i * w
  let all ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← 4#usize * m
  let all1 ←
    release.differences_loop0 { start := 0#usize, «end» := i2 } attempt w all
  let i3 ← 4#usize * w
  let all2 ←
    release.differences_loop1 { start := 0#usize, «end» := i3 } view1 all1
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) all2

/-- [serac::release::weighed]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.weighed_loop0.body
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (limits : view.Limits)
  (z : Array seed_engine.k.K 8#usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (top : alloc.vec.Vec seed_engine.k.K)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K) × mldsa.keccak.Stream) ((alloc.vec.Vec seed_engine.k.K) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, s))
  | some slot =>
    let (v, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64 24#usize)))
        limits.slots slot
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) all
    let s1 := alloc.vec.Vec.deref v1
    let (k, s2) ←
      release.on_top
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } z v s1 s
    let top1 ← alloc.vec.Vec.push top k
    ok (cont (iter1, top1, s2))

/-- [serac::release::weighed]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.weighed_loop0
  (iter : core.ops.range.Range Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (limits : view.Limits) (top : alloc.vec.Vec seed_engine.k.K)
  (z : Array seed_engine.k.K 8#usize) (s : mldsa.keccak.Stream)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec seed_engine.k.K) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, top1, s1) => release.weighed_loop0.body f i i1 i2 i3 i4 i5 i6
      a i7 i8 b limits z all iter1 top1 s1)
    (iter, top, s)

/-- [serac::release::weighed]: loop body 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.weighed_loop1.body
  (view1 : view.View) (rest : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (low : seed_engine.fq.F)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.fq.F ×
    mldsa.keccak.Stream) seed_engine.fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some g =>
    let s1 := alloc.vec.Vec.deref view1.low
    let f ← release.group rest s1 g
    let (f1, s2) ← seed_engine.fq.F.draw s
    let f2 ← seed_engine.fq.F.times f f1
    let low1 ← seed_engine.fq.F.plus low f2
    ok (cont (iter1, low1, s2))

/-- [serac::release::weighed]: loop 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.weighed_loop1
  (iter : core.ops.range.Range Std.Usize) (view1 : view.View)
  (rest : Slice Std.U32) (low : seed_engine.fq.F) (s : mldsa.keccak.Stream) :
  Result seed_engine.fq.F
  := do
  loop
    (fun (iter1, low1, s1) => release.weighed_loop1.body view1 rest iter1 low1
      s1)
    (iter, low, s)

/-- [serac::release::weighed]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.weighed
  (c : nunatak_cores.profile.Profile) (limits : view.Limits)
  (d : Array Std.U8 64#usize) (view1 : view.View) (attempt : attempts.Attempt)
  (rest : Slice Std.U32) :
  Result ((alloc.vec.Vec seed_engine.k.K) × seed_engine.fq.F)
  := do
  let e ← nunatak_cores.profile.Profile.small c
  let top := alloc.vec.Vec.with_capacity seed_engine.k.K c.slots
  let z ← seed_engine.k.K.powers e
  let s ← lift (Array.to_slice d)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let s2 ← seed_engine.hash.oracle (Rust.toStr "serac/weights") s1
  let all ← release.differences e.m view1 attempt
  let (top1, s3) ←
    release.weighed_loop0 { start := 0#usize, «end» := c.slots } c.form 
      c.n c.f c.stages c.nonce_digits c.block_digits c.middle c.cell_bits
      c.masks c.slots c.approvers c.sealed limits top z s2 all
  let i ← core.num.Usize.div_ceil profile.CORE 11#usize
  let low ←
    release.weighed_loop1 { start := 0#usize, «end» := i } view1 rest
      seed_engine.fq.F.ZERO s3
  ok (top1, low)

/-- [serac::release::{impl core::ops::drop::Drop for serac::release::Wires}::drop]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.Wires.Insts.CoreOpsDropDrop.drop
  (self : release.Wires) : Result release.Wires := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.top
  let f ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes self.low
  let i ←
    zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes self.gap
  let k ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes self.test
  ok { top := v, low := f, gap := i, test := k }

/-- [serac::release::wires]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.wires_loop.body
  (limits : view.Limits) (weights : Slice seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (top : alloc.vec.Vec seed_engine.k.K)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some s =>
    let i ← rule.TOP_WIRE
    let b ← view.Limits.holds limits i
    let k ←
      if b
      then
        do
        let k1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.k.K) top s
        let k2 ← Slice.index_usize weights s
        seed_engine.k.K.times k1 k2
      else ok seed_engine.k.K.ZERO
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) top s
    let top1 := index_mut_back k
    ok (cont (iter1, top1))

/-- [serac::release::wires]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.wires_loop
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  (weights : Slice seed_engine.k.K) (top : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, top1) => release.wires_loop.body limits weights iter1 top1)
    (iter, top)

/-- [serac::release::wires]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.wires
  (c : nunatak_cores.profile.Profile) (limits : view.Limits)
  (d : Array Std.U8 64#usize) (view1 : view.View) (attempt : attempts.Attempt)
  (t : ((Slice Std.U32) × Std.U64 × items.Kit))
  (weights : Slice seed_engine.k.K) :
  Result release.Wires
  := do
  let (rest, point, kit) := t
  let (top, low) ← release.weighed c limits d view1 attempt rest
  let s ← nunatak_cores.profile.Profile.small c
  let a ← seed_engine.k.K.powers s
  let i ← deposits.failing kit view1.d
  let test ← deposits.embed a i
  let i1 ← seed_engine.prime.sub point view1.d
  let v ←
    release.wires_loop { start := 0#usize, «end» := c.slots } limits weights
      top
  let i2 ← rule.LOW_WIRE
  let b ← view.Limits.holds limits i2
  let low1 ← if b
             then ok low
             else ok seed_engine.fq.F.ZERO
  let i3 ← rule.MASK_WIRE
  let b1 ← view.Limits.holds limits i3
  let i4 ← if b1
           then ok i1
           else ok 0#u64
  let i5 ← rule.TEST_WIRE
  let b2 ← view.Limits.holds limits i5
  if b2
  then
    let k ← Slice.index_usize weights kit.slot
    let k1 ← seed_engine.k.K.times test k
    ok { top := v, low := low1, gap := i4, test := k1 }
  else ok { top := v, low := low1, gap := i4, test := seed_engine.k.K.ZERO }

/-- [serac::release::weights]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.weights_loop.body
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (signers : Std.U32) (me : Std.Usize)
  (e : seed_engine.small.Small) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i9 ←
      nunatak_cores.profile.Profile.slot
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } s
    let i10 ← seed_engine.small.Small.lagrange_at e signers me i9
    let k ← seed_engine.k.K.embed e i10
    let out1 ← alloc.vec.Vec.push out k
    ok (cont (iter1, out1))

/-- [serac::release::weights]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.weights_loop
  (iter : core.ops.range.Range Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (signers : Std.U32) (me : Std.Usize) (e : seed_engine.small.Small)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => release.weights_loop.body f i i1 i2 i3 i4 i5 i6 a i7
      i8 b signers me e iter1 out1)
    (iter, out)

/-- [serac::release::weights]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.weights
  (c : nunatak_cores.profile.Profile) (signers : Std.U32) (me : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let e ← nunatak_cores.profile.Profile.small c
  release.weights_loop { start := 0#usize, «end» := c.slots } c.form 
    c.n c.f c.stages c.nonce_digits c.block_digits c.middle c.cell_bits 
    c.masks c.slots c.approvers c.sealed signers me e (alloc.vec.Vec.new
    seed_engine.k.K)

/-- [serac::release::message]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.message_loop0.body
  (limits : view.Limits) («from» : release.Sources)
  (drawn : seed_engine.draw.Outside) (x : release.Wires) (k : seed_engine.k.K)
  (i : Std.U32) (i1 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (seed_engine.k.K × seed_engine.fq.F ×
  seed_engine.prime.Six × seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K))) (alloc.vec.Vec (seed_engine.k.K × seed_engine.fq.F ×
    seed_engine.prime.Six × seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i2 =>
    let i3 ← rule.BLINDS
    let b ← view.Limits.holds limits i3
    let b1 ← if b
             then ok i2
             else ok 0#usize
    let t ← release.terms «from» drawn x i2 b1 (k, i, i1)
    let all1 ← alloc.vec.Vec.push all t
    ok (cont (iter1, all1))

/-- [serac::release::message]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.message_loop0
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  («from» : release.Sources) (drawn : seed_engine.draw.Outside)
  (x : release.Wires) (k : seed_engine.k.K) (i : Std.U32) (i1 : Std.U64)
  (all : alloc.vec.Vec (seed_engine.k.K × seed_engine.fq.F ×
  seed_engine.prime.Six × seed_engine.k.K)) :
  Result (alloc.vec.Vec (seed_engine.k.K × seed_engine.fq.F ×
    seed_engine.prime.Six × seed_engine.k.K))
  := do
  loop
    (fun (iter1, all1) => release.message_loop0.body limits «from» drawn x k i
      i1 iter1 all1)
    (iter, all)

/-- [serac::release::message]: loop body 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.message_loop1.body
  (share : key.Share) (i : Std.U32) (a : Array Std.U8 64#usize)
  (k : profile.Kind) (i1 : Std.Usize) (i2 : Std.Usize)
  (f : nunatak_cores.profile.Form) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize)
  (i9 : Std.Usize) (a1 : Array Std.Usize 4#usize) (i10 : Std.Usize)
  (i11 : Std.Usize) (b : Bool) (b1 : Bool) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a5 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a6 : Array Std.U8 64#usize) (i12 : Std.Usize)
  (a7 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a8 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (seed_engine.k.K × seed_engine.fq.F ×
  seed_engine.prime.Six × seed_engine.k.K)) (z : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K)) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec
    (seed_engine.k.K × seed_engine.fq.F × seed_engine.prime.Six ×
    seed_engine.k.K)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (all, z))
  | some o2 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let s1 ←
      sign.Step.pads { signers := i, d := a }
        {
          group :=
            {
              profile :=
                {
                  kind := k,
                  t := i1,
                  scale := i2,
                  cores :=
                    {
                      form := f,
                      n := i3,
                      f := i4,
                      stages := i5,
                      nonce_digits := i6,
                      block_digits := i7,
                      middle := i8,
                      cell_bits := i9,
                      masks := a1,
                      slots := i10,
                      approvers := i11,
                      sealed := b
                    },
                  sealed := b1
                },
              holders := a2,
              setup := a3,
              kid := a4,
              pk := v,
              t := a5,
              a := m,
              tr := a6
            },
          me := i12,
          own := a7,
          s1 := v1,
          s2 := v2,
          ring := v3,
          gamma := v4,
          tag := p,
          tags := p1,
          sigmas := v5,
          origin := o,
          keys := a8
        } layer i13 (Rust.toStr "serac/release-pad") 0#usize
    let i14 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let (s2, _) ← release.pad s s1 (share.me < i14)
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z)
    let i15 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let s4 ←
      sign.Step.pads { signers := i, d := a }
        {
          group :=
            {
              profile :=
                {
                  kind := k,
                  t := i1,
                  scale := i2,
                  cores :=
                    {
                      form := f,
                      n := i3,
                      f := i4,
                      stages := i5,
                      nonce_digits := i6,
                      block_digits := i7,
                      middle := i8,
                      cell_bits := i9,
                      masks := a1,
                      slots := i10,
                      approvers := i11,
                      sealed := b
                    },
                  sealed := b1
                },
              holders := a2,
              setup := a3,
              kid := a4,
              pk := v,
              t := a5,
              a := m,
              tr := a6
            },
          me := i12,
          own := a7,
          s1 := v1,
          s2 := v2,
          ring := v3,
          gamma := v4,
          tag := p,
          tags := p1,
          sigmas := v5,
          origin := o,
          keys := a8
        } layer i15 (Rust.toStr "serac/response") 0#usize
    let i16 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let (s5, _) ← sign.pad s3 s4 (share.me < i16)
    let z1 := deref_mut_back1 s5
    let all1 := deref_mut_back s2
    ok (cont (iter1, all1, z1))

/-- [serac::release::message]: loop 1:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.message_loop1
  (share : key.Share) (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (a : Array Std.U8 64#usize) (k : profile.Kind) (i1 : Std.Usize)
  (i2 : Std.Usize) (f : nunatak_cores.profile.Form) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (a1 : Array Std.Usize 4#usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (b : Bool) (b1 : Bool)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a5 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a6 : Array Std.U8 64#usize) (i12 : Std.Usize) (a7 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.U64)
  (p : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a8 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (all : alloc.vec.Vec (seed_engine.k.K × seed_engine.fq.F ×
  seed_engine.prime.Six × seed_engine.k.K)) (others : alloc.vec.Vec Std.Usize)
  (z : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (seed_engine.k.K × seed_engine.fq.F ×
    seed_engine.prime.Six × seed_engine.k.K)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all1, z1) => release.message_loop1.body share i a k i1 i2 f i3
      i4 i5 i6 i7 i8 i9 a1 i10 i11 b b1 a2 a3 a4 v a5 m a6 i12 a7 v1 v2 v3 v4 p
      p1 v5 o a8 layer others iter1 all1 z1)
    (iter, all, z)

/-- [serac::release::message]: loop body 2:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.message_loop2.body
  (share : key.Share) (a : Array Std.U8 64#usize) (limits : view.Limits)
  («from» : release.Sources) (drawn : seed_engine.draw.Outside)
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.U32) (last : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, last))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i
    if i1 = share.me
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          seed_engine.program.Wire 3#usize)) «from».keys i
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z)
      let (s2, s3) ← release.cover limits a share.me a1 drawn s s1
      let z1 := deref_mut_back1 s3
      let last1 := deref_mut_back s2
      ok (cont (iter1, z1, last1))
    else ok (cont (iter1, z, last))

/-- [serac::release::message]: loop 2:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.message_loop2
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize) (limits : view.Limits) («from» : release.Sources)
  (drawn : seed_engine.draw.Outside) (signers : alloc.vec.Vec Std.Usize)
  (z : alloc.vec.Vec Std.U32) (last : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1, last1) => release.message_loop2.body share a limits «from»
      drawn signers iter1 z1 last1)
    (iter, z, last)

/-- [serac::release::message]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.message
  (step : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (p : (release.Sources × seed_engine.draw.Outside)) (view1 : view.View)
  (attempt : attempts.Attempt) (held : ((Slice Std.U32) × Std.U64 × items.Kit))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let («from», drawn) := p
  let signers ← seed_engine.program.members step.signers
  let at_slots ←
    release.weights share.group.profile.cores step.signers share.me
  let s := alloc.vec.Vec.deref at_slots
  let x ←
    release.wires share.group.profile.cores limits step.d view1 attempt held s
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      at_slots 0#usize
  let i ← seed_engine.fq.lagrange step.signers share.me
  let i1 ← seed_engine.prime.lagrange step.signers share.me
  let i2 ← share.group.profile.cores.f + 1#usize
  let all :=
    alloc.vec.Vec.with_capacity (seed_engine.k.K × seed_engine.fq.F ×
      seed_engine.prime.Six × seed_engine.k.K) i2
  let i3 ← share.group.profile.cores.f + 1#usize
  let all1 ←
    release.message_loop0 { start := 0#usize, «end» := i3 } limits «from» drawn
      x k i i1 all
  let others ← sign.Step.others step share.me limits
  let z ← sign.Step.response step share view1 attempt
  let i4 := alloc.vec.Vec.len others
  let (all2, z1) ←
    release.message_loop1 share { start := 0#usize, «end» := i4 } step.signers
      step.d share.group.profile.kind share.group.profile.t
      share.group.profile.scale share.group.profile.cores.form
      share.group.profile.cores.n share.group.profile.cores.f
      share.group.profile.cores.stages share.group.profile.cores.nonce_digits
      share.group.profile.cores.block_digits share.group.profile.cores.middle
      share.group.profile.cores.cell_bits share.group.profile.cores.masks
      share.group.profile.cores.slots share.group.profile.cores.approvers
      share.group.profile.cores.sealed share.group.profile.sealed
      share.group.holders share.group.setup share.group.kid share.group.pk
      share.group.t share.group.a share.group.tr share.me share.own share.s1
      share.s2 share.ring share.gamma share.tag share.tags share.sigmas
      share.origin share.keys layer all1 others z
  let start := alloc.vec.Vec.len out
  let s1 := alloc.vec.Vec.deref view1.parts
  let i5 ← share.group.profile.cores.stages + 1#usize
  let i6 ← view.Limits.sent_bytes limits s1 i5 share.me
  let i7 ← i6 + 64#usize
  let out1 ← alloc.vec.Vec.reserve Global out i7
  let s2 := alloc.vec.Vec.deref all2
  let (last, out2) ← release.put s2 out1
  let i8 ← share.group.profile.cores.f + 1#usize
  let (z2, last1) ←
    release.message_loop2 share { start := 0#usize, «end» := i8 } step.d limits
      «from» drawn signers z1 last
  let s3 := alloc.vec.Vec.deref z2
  ct.open_slice core.marker.CopyU32 s3
  let s4 := alloc.vec.Vec.deref last1
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s4
  let s5 := alloc.vec.Vec.deref z2
  let out4 ← seed_engine.wire.put_values out3 s5 23#usize
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      out4 { start }
  ct.open_slice core.marker.CopyU8 s6
  let all3 ← alloc.vec.Vec.clear Global all2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (TupleABCD.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket
      seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
      all3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) last1
  ok out4

/-- [serac::release::sources]: loop body 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop_body]
def _root_.serac.release.sources_loop.body
  (keepers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Array seed_engine.program.Wire 3#usize))
  (p : seed_engine.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    seed_engine.program.Wire 3#usize)) × seed_engine.program.Program)
    ((alloc.vec.Vec (Array seed_engine.program.Wire 3#usize)) ×
    seed_engine.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, p))
  | some i =>
    let i1 ← Slice.index_usize keepers i
    let (w, p1) ←
      seed_engine.program.Program.source p (seed_engine.program.Family.Known i1
        0#u32) seed_engine.program.Ring.K 2#usize
    let (w1, p2) ←
      seed_engine.program.Program.source p1 (seed_engine.program.Family.Known
        i1 0#u32) seed_engine.program.Ring.F 1#usize
    let (w2, p3) ←
      seed_engine.program.Program.source p2 (seed_engine.program.Family.Known
        i1 0#u32) seed_engine.program.Ring.P 6#usize
    let keys1 ←
      alloc.vec.Vec.push keys (Array.make 3#usize [ w, w1, w2 ] : Array
        seed_engine.program.Wire 3#usize)
    ok (cont (iter1, keys1, p3))

/-- [serac::release::sources]: loop 0:
    Source: 'serac/src/release.rs' -/
@[rust_loop]
def _root_.serac.release.sources_loop
  (iter : core.ops.range.Range Std.Usize) (keepers : Slice Std.Usize)
  (keys : alloc.vec.Vec (Array seed_engine.program.Wire 3#usize))
  (p : seed_engine.program.Program) :
  Result ((alloc.vec.Vec (Array seed_engine.program.Wire 3#usize)) ×
    seed_engine.program.Program)
  := do
  loop
    (fun (iter1, keys1, p1) => release.sources_loop.body keepers iter1 keys1
      p1)
    (iter, keys, p)

/-- [serac::release::sources]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.sources
  (terms : seed_engine.keys.Terms) (keepers : Slice Std.Usize)
  (slot : Std.Usize) :
  Result (core.result.Result release.Sources seed_engine.Abort)
  := do
  let i ← 1#u32 <<< terms.n
  let all ← i - 1#u32
  let count := Slice.len keepers
  let p ←
    seed_engine.program.Program.new terms
      {
        preparers := all,
        outsiders := 0#u32,
        wide := all,
        narrow := all,
        folds := (terms.slots = 1#usize)
      }
  let (top, p1) ← seed_engine.program.Program.source_in_all_slots p count
  let (keys, p2) ←
    release.sources_loop { start := 0#usize, «end» := count } keepers
      (alloc.vec.Vec.new (Array seed_engine.program.Wire 3#usize)) p1
  let (low, p3) ←
    seed_engine.program.Program.source p2 seed_engine.program.Family.All
      seed_engine.program.Ring.F count
  let i1 ← 6#usize * count
  let (mask, p4) ←
    seed_engine.program.Program.source p3 seed_engine.program.Family.All
      seed_engine.program.Ring.P i1
  let p5 ← seed_engine.program.Program.turn_to p4 slot
  let (w, p6) ←
    seed_engine.program.Program.source p5 seed_engine.program.Family.All
      seed_engine.program.Ring.K count
  let r ← seed_engine.program.Program.outside p6
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok
      { plan := val, keys, top, blinds := (Array.make 3#usize [ low, mask, w ])
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      release.Sources (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::release::send]:
    Source: 'serac/src/release.rs' -/
def _root_.serac.release.send
  (step : sign.Step) (share : key.Share) (keys : seed_engine.keys.Keys)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (view1 : view.View) (attempt : attempts.Attempt)
  (held : ((Slice Std.U32) × Std.U64 × items.Kit)) (out : alloc.vec.Vec Std.U8)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let (_, _, k) := held
  let v ← seed_engine.program.members step.signers
  let i ← share.group.profile.cores.f + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) v { «end» := i }
  let r ← release.sources keys.terms s k.slot
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← lift (Array.to_slice share.group.kid)
    let s2 ← lift (Array.to_slice step.d)
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
    let «name» ← seed_engine.hash.digest (Rust.toStr "serac/release") s3
    let drawn ← seed_engine.draw.outside keys val.plan «name»
    let out1 ←
      release.message step share layer limits (val, drawn) view1 attempt held
        out
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, out)

/-- Trait implementation: [serac::release::{impl core::ops::drop::Drop for serac::release::Wires}]
    Source: 'serac/src/release.rs' -/
@[reducible]
def _root_.serac.release.Wires.Insts.CoreOpsDropDrop : core.ops.drop.Drop release.Wires := {
  drop := release.Wires.Insts.CoreOpsDropDrop.drop
}

end serac
