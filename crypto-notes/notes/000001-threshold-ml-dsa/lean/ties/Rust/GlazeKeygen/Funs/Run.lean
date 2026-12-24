-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.GlazeKeygen.Funs.AllocSrcVecMod
import Rust.GlazeKeygen.Funs.Class
import Rust.GlazeKeygen.Funs.CoreSrcArrayEquality
import Rust.GlazeKeygen.Funs.Draws
import Rust.GlazeKeygen.Funs.Lib
import Rust.GlazeKeygen.Funs.Points
import Rust.GlazeKeygen.Funs.Rests
import Rust.GlazeKeygen.Funs.Sets
import Rust.GlazeKeygen.Funs.Store
import Rust.GlazeKeygen.Funs.ZeroizeSrcLib
import Rust.Pingo.Models
import Rust.PingoKeys.Models
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::run::RUNS]
    Source: 'glaze/keygen/src/run.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.run.RUNS : Result Std.U32 := 1#u32 <<< 20#i32

/-- [glaze_keygen::run::CENTRE]
    Source: 'glaze/keygen/src/run.rs' -/
@[global_simps, irreducible]
def _root_.glaze_keygen.run.CENTRE : Result Std.I32 := 1#i32 <<< 18#i32

/-- [glaze_keygen::run::keyed]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.keyed
  (label : Str) («name» : Array Std.U8 64#usize)
  (ends : Array Std.Usize 2#usize) (more : Slice Std.U8) (ct1 : Slice Std.U8)
  (ss : Array Std.U8 32#usize) :
  Result mldsa.keccak.Xof
  := do
  let s ← lift (Array.to_slice «name»)
  let i ← Array.index_usize ends 0#usize
  let a ← number i
  let s1 ← lift (Array.to_slice a)
  let i1 ← Array.index_usize ends 1#usize
  let a1 ← number i1
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice ss)
  let s4 ←
    lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, more, ct1, s3 ]))
  hash label s4

/-- [glaze_keygen::run::cover]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.cover_loop.body
  («from» : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some b =>
    let i ← Slice.index_usize «from» b
    let i1 ← Slice.index_usize «to» b
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update «to» b i2
    ok (cont (iter1, s))

/-- [glaze_keygen::run::cover]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.cover_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Slice Std.U8)
  («to» : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, to1) => run.cover_loop.body «from» iter1 to1)
    (iter, «to»)

/-- [glaze_keygen::run::cover]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.cover
  (pad : mldsa.keccak.Stream) («from» : Slice Std.U8) («to» : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let (pad1, to1) ← mldsa.keccak.Stream.squeeze pad «to»
  let to2 ← run.cover_loop { start := 0#usize, «end» := 32#usize } «from» to1
  ok (pad1, to2)

/-- [glaze_keygen::run::uncover]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.uncover_loop.body
  (sealed : Slice Std.U8) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (seeds : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8)) (mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, seeds))
  | some «at» =>
    let x ← Slice.index_usize places «at»
    let i ← 32#usize * «at»
    let i1 ← 32#usize * «at»
    let i2 ← i1 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sealed { start := i, «end» := i2 }
    let i3 ← 32#usize * x
    let i4 ← 32#usize * x
    let i5 ← i4 + 32#usize
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
        { start := i3, «end» := i5 }
    let (pad1, s2) ← run.cover pad s s1
    let seeds1 := index_mut_back s2
    ok (cont (iter1, pad1, seeds1))

/-- [glaze_keygen::run::uncover]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.uncover_loop
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (sealed : Slice Std.U8) (places : Slice Std.Usize) (seeds : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, seeds1) => run.uncover_loop.body sealed places iter1
      pad1 seeds1)
    (iter, pad, seeds)

/-- [glaze_keygen::run::uncover]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.uncover
  (pad : mldsa.keccak.Stream) (sealed : Slice Std.U8)
  (places : Slice Std.Usize) (seeds : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let i := Slice.len places
  run.uncover_loop { start := 0#usize, «end» := i } pad sealed places seeds

/-- [glaze_keygen::run::image]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.image_loop.body
  (x : Slice (Array Std.U32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v r
    let i ← l + r
    let a1 ← Slice.index_usize x i
    let a2 ← mldsa.ring.add_assign a a1
    let v1 := index_mut_back a2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_keygen::run::image]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.image_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (l : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => run.image_loop.body x l iter1 out1)
    (iter, out)

/-- [glaze_keygen::run::image]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.image
  (s : store.Setup) (rho : Array Std.U8 32#usize)
  (x : Slice (Array Std.U32 256#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (l, k) ← class.Class.parts s.class
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      k
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze.params.Row) s.class.rows 0#usize
  let s1 ← glaze.params.Format.set r.format
  let m ← mldsa.sample.expand_a s1 rho
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U32 256#usize)) x { «end» := l }
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) out
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s4 ← mldsa.ring.Matrix.times m s2 s3
  let v2 := deref_mut_back1 s4
  let out1 := deref_mut_back v2
  run.image_loop { start := 0#usize, «end» := k } x l out1

/-- [glaze_keygen::run::view]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.view
  (s : store.Setup) (listed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s1 ← lift (Array.to_slice s.did)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, listed ]))
  let x ← hash (Rust.toStr "glaze/key-view") s2
  mldsa.keccak.Xof.digest64 x

/-- [glaze_keygen::run::toss]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.toss
  (sid : Array Std.U8 64#usize) (coins : Slice Std.U8) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, coins ]))
  let x ← hash (Rust.toStr "glaze/key-toss") s1
  let stream ← mldsa.keccak.Xof.finish x
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let (stream1, s3) ← mldsa.keccak.Stream.squeeze stream s2
  let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
  let (_, s5) ← mldsa.keccak.Stream.squeeze stream1 s4
  let a2 := to_slice_mut_back s3
  let a3 := to_slice_mut_back1 s5
  ok (a2, a3)

/-- [glaze_keygen::run::long]: loop body 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.long_loop0_loop0.body
  (sums : Slice (Array Std.U32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some c =>
    let a ← Slice.index_usize sums j
    let i ← Array.index_usize a c
    let i1 ← mldsa.ring.centre i
    let i2 ← core.num.I32.abs i1
    let i3 ← run.CENTRE
    ok (cont (iter1, found || (i2 >= i3)))

/-- [glaze_keygen::run::long]: loop 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.long_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U32 256#usize)) (found : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => run.long_loop0_loop0.body sums j iter1 found1)
    (iter, found)

/-- [glaze_keygen::run::long]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.long_loop0.body
  (sums : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let found1 ←
      run.long_loop0_loop0 { start := 0#usize, «end» := 256#usize } sums found
        j
    ok (cont (iter1, found1))

/-- [glaze_keygen::run::long]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.long_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.U32 256#usize)) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => run.long_loop0.body sums iter1 found1)
    (iter, found)

/-- [glaze_keygen::run::long]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.long (sums : Slice (Array Std.U32 256#usize)) : Result Bool := do
  let i := Slice.len sums
  run.long_loop0 { start := 0#usize, «end» := i } sums false

/-- [glaze_keygen::run::opened]: loop body 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.opened_loop0_loop0.body
  (r : pingo.wire.Reader) (part : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (Array
    Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, sums))
  | some x =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) sums x
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) part x
    let a2 ← mldsa.ring.add_assign a a1
    let sums1 := index_mut_back a2
    ok (cont (iter1, sums1))

/-- [glaze_keygen::run::opened]: loop 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.opened_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (sums : alloc.vec.Vec (Array Std.U32 256#usize))
  (part : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec (Array Std.U32
    256#usize)))
  := do
  loop
    (fun (iter1, sums1) => run.opened_loop0_loop0.body r part iter1 sums1)
    (iter, sums)

/-- [glaze_keygen::run::opened]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.opened_loop0.body
  (sid : Array Std.U8 64#usize) (listed : Slice Std.U8) (polys : Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : Slice Std.U8) (i : Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U32 256#usize))
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.Usize × (alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (core.result.Result
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U32 256#usize)))) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let r ← pingo.wire.Reader.done { b := s, «at» := i }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (done (core.result.Result.Ok (sums, images)))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec
          (alloc.vec.Vec (Array Std.U32 256#usize)))) (core.convert.FromSame
          pingo.Abort) residual
      ok (done r1)
  | some j =>
    let i1 ← store.PACKED * polys
    let i2 ← i1 + 32#usize
    let (r, r1) ← pingo.wire.Reader.take { b := s, «at» := i } i2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ← lift (Array.to_slice sid)
      let a ← number j
      let s2 ← lift (Array.to_slice a)
      let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, val ]))
      let x ← hash (Rust.toStr "glaze/key-commit") s3
      let com ← mldsa.keccak.Xof.digest64 x
      let i3 ← 64#usize * j
      let i4 ← 64#usize * j
      let i5 ← i4 + 64#usize
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) listed
          { start := i3, «end» := i5 }
      let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 com s4
      if b
      then ok (done (core.result.Result.Err pingo.Abort.Test))
      else
        let i6 ← store.PACKED * first
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) val
            { «end» := i6 }
        let r2 ← store.unpack s5
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i7 ← store.PACKED * first
          let i8 ← store.PACKED * polys
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) val
              { start := i7, «end» := i8 }
          let r3 ← store.unpack s6
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let images1 ← alloc.vec.Vec.push images val2
            let (s7, i9, sums1) ←
              run.opened_loop0_loop0 { start := 0#usize, «end» := first } r1
                sums val1
            ok (cont (iter1, s7, i9, sums1, images1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec
                (alloc.vec.Vec (Array Std.U32 256#usize))))
                (core.convert.FromSame pingo.Abort) residual
            ok (done r4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec
              (alloc.vec.Vec (Array Std.U32 256#usize))))
              (core.convert.FromSame pingo.Abort) residual
          ok (done r3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec
          (alloc.vec.Vec (Array Std.U32 256#usize)))) (core.convert.FromSame
          pingo.Abort) residual
      ok (done r2)

/-- [glaze_keygen::run::opened]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.opened_loop0
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (listed : Slice Std.U8) (s : Slice Std.U8) (i : Std.Usize)
  (polys : Std.Usize) (first : Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U32 256#usize))
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (core.result.Result ((alloc.vec.Vec (Array Std.U32 256#usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))) pingo.Abort)
  := do
  loop
    (fun (iter1, s1, i1, sums1, images1) => run.opened_loop0.body sid listed
      polys first iter1 s1 i1 sums1 images1)
    (iter, s, i, sums, images)

/-- [glaze_keygen::run::opened]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.opened
  (s : store.Setup) (sid : Array Std.U8 64#usize) (listed : Slice Std.U8)
  (openings : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec (Array Std.U32 256#usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))) pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new openings
  let polys ← store.Setup.opened s
  let (_, i) ← class.Class.parts s.class
  let first ← polys - i
  let a := Array.repeat 256#usize 0#u32
  let sums ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      first
  let i1 ← class.Class.n s.class
  run.opened_loop0 { start := 0#usize, «end» := i1 } sid listed r.b r.at polys
    first sums (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U32 256#usize)))

/-- [glaze_keygen::run::aligned]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.aligned_loop.body
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (least : Std.Usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    let v ← points.through images least i1
    let v1 ← Slice.index_usize images j
    let b ←
      alloc.vec.partial_eq.PartialEqVec.ne (Array.Insts.CoreCmpPartialEqArray
        256#usize core.cmp.PartialEqU32) v v1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [glaze_keygen::run::aligned]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.aligned_loop
  (iter : core.ops.range.Range Std.Usize)
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (least : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => run.aligned_loop.body images least iter1)
    iter

/-- [glaze_keygen::run::aligned]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.aligned
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (least : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len images
  run.aligned_loop { start := least, «end» := i } images least

/-- [glaze_keygen::run::record]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.record_loop.body
  (less : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some x =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t x
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        less
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v x
    let a2 ← mldsa.ring.sub_assign a a1
    let t1 := index_mut_back a2
    ok (cont (iter1, t1))

/-- [glaze_keygen::run::record]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.record_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (less : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => run.record_loop.body less iter1 t1)
    (iter, t)

/-- [glaze_keygen::run::record]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.record
  (s : store.Setup) (sid : Array Std.U8 64#usize)
  (tossed : ((Array Std.U8 32#usize) × (Array Std.U8 64#usize)))
  (listed : Slice Std.U8) (openings : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let r ← run.opened s sid listed openings
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze.params.Row) s.class.rows 0#usize
    let (sums, images) := val
    let s1 := alloc.vec.Vec.deref images
    let b ← run.aligned s1 r1.t
    if b
    then
      let s2 := alloc.vec.Vec.deref images
      let t ← points.through s2 r1.t 0#u32
      let b1 := core.option.Option.is_some s.class.centre
      if b1
      then
        let s3 := alloc.vec.Vec.deref sums
        let b2 ← run.long s3
        if b2
        then ok (core.result.Result.Err pingo.Abort.Test)
        else
          let (a, a1) := tossed
          let s4 := alloc.vec.Vec.deref sums
          let less ← run.image s a s4
          let i := alloc.vec.Vec.len t
          let t1 ← run.record_loop { start := 0#usize, «end» := i } t less
          let s5 ← lift (Array.to_slice sid)
          let s6 ← lift (Array.to_slice (Array.make 2#usize [ s5, listed ]))
          let x ← hash (Rust.toStr "glaze/key-list") s6
          let lst ← mldsa.keccak.Xof.digest64 x
          let s7 ← lift (Array.to_slice s.did)
          let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
          let s8 ← lift (Array.to_slice sid)
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
          let s9 ← lift (Array.to_slice lst)
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s9
          let s10 ← lift (Array.to_slice a1)
          let out3 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s10
          let s11 ← lift (Array.to_slice a)
          let out4 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s11
          let s12 := alloc.vec.Vec.deref sums
          let out5 ← store.pack s12 out4
          let s13 := alloc.vec.Vec.deref t1
          let out6 ← store.pack s13 out5
          ok (core.result.Result.Ok out6)
      else
        let s3 ← lift (Array.to_slice sid)
        let s4 ← lift (Array.to_slice (Array.make 2#usize [ s3, listed ]))
        let x ← hash (Rust.toStr "glaze/key-list") s4
        let lst ← mldsa.keccak.Xof.digest64 x
        let s5 ← lift (Array.to_slice s.did)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
        let s6 ← lift (Array.to_slice sid)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
        let s7 ← lift (Array.to_slice lst)
        let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s7
        let (a, a1) := tossed
        let s8 ← lift (Array.to_slice a1)
        let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s8
        let s9 ← lift (Array.to_slice a)
        let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s9
        let s10 := alloc.vec.Vec.deref sums
        let out5 ← store.pack s10 out4
        let s11 := alloc.vec.Vec.deref t
        let out6 ← store.pack s11 out5
        ok (core.result.Result.Ok out6)
    else ok (core.result.Result.Err pingo.Abort.Test)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::run::holdings]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.holdings_loop.body
  (n : Std.Usize) (i : Std.Usize) (others : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (Std.U32 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × Std.U8))) (alloc.vec.Vec (Std.U32 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some x =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        others x
    let holders ← sets.with i i1
    let i2 ← sets.dealer n holders
    let i3 ← lift (UScalar.cast .U8 i2)
    let held1 ← alloc.vec.Vec.push held (holders, i3)
    ok (cont (iter1, held1))

/-- [glaze_keygen::run::holdings]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.holdings_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (held : alloc.vec.Vec (Std.U32 × Std.U8)) (others : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (Std.U32 × Std.U8))
  := do
  loop
    (fun (iter1, held1) => run.holdings_loop.body n i others iter1 held1)
    (iter, held)

/-- [glaze_keygen::run::holdings]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.holdings
  (n : Std.Usize) (m : Std.Usize) (i : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (Std.U32 × Std.U8)) pingo.Abort)
  := do
  let i1 ← n - 1#usize
  let i2 ← m - 1#usize
  let i3 ← sets.choose i1 i2
  let r ← space (Std.U32 × Std.U8) i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i4 ← n - 1#usize
    let i5 ← m - 1#usize
    let others ← sets.subsets i4 i5
    let i6 := alloc.vec.Vec.len others
    let held ←
      run.holdings_loop { start := 0#usize, «end» := i6 } n i val others
    ok (core.result.Result.Ok held)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Std.U32 × Std.U8)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_keygen::run::dealt_by]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.dealt_by_loop.body
  (held : Slice (Std.U32 × Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let (_, i) ← Slice.index_usize held x
    let i1 ← lift (UScalar.cast .Usize i)
    if i1 = j
    then let out1 ← alloc.vec.Vec.push out x
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_keygen::run::dealt_by]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.dealt_by_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice (Std.U32 × Std.U8))
  (j : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => run.dealt_by_loop.body held j iter1 out1)
    (iter, out)

/-- [glaze_keygen::run::dealt_by]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.dealt_by
  (held : Slice (Std.U32 × Std.U8)) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len held
  run.dealt_by_loop { start := 0#usize, «end» := i } held j (alloc.vec.Vec.new
    Std.Usize)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::draw]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.draw
  (N : Std.Usize) (self : run.KeyGen) (kind : Std.U8) (x : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.run
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let i ← lift (UScalar.cast .U32 x)
  let a1 ← lift (core.num.U32.to_le_bytes i)
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let x1 ← hash (Rust.toStr "glaze/key-draw") s3
  secret N x1

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::other]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.other
  (self : run.KeyGen) (a : Std.Usize) : Result Std.Usize := do
  let i ← lift (core.convert.num.FromUsizeBool.from (a >= self.i))
  a + i

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::seal]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.seal_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (dealt : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (pad : mldsa.keccak.Stream)
  (sealed : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × mldsa.keccak.Stream × (Array Std.U8 32#usize)) (alloc.vec.Vec
    Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let x ← Slice.index_usize dealt «at»
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U8)) v x
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let i3 ← 32#usize * x
      let i4 ← 32#usize * x
      let i5 ← i4 + 32#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := i3, «end» := i5 }
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut sealed)
      let (pad1, s2) ← run.cover pad s s1
      let sealed1 := to_slice_mut_back s2
      let s3 ← lift (Array.to_slice sealed1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
      ok (cont (iter1, out1, pad1, sealed1))
    else ok (cont (iter1, out, pad, sealed))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::seal]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.seal_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (dealt : Slice Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pad : mldsa.keccak.Stream) (sealed : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, pad1, sealed1) => run.KeyGen.seal_loop.body v z j dealt
      iter1 out1 pad1 sealed1)
    (iter, out, pad, sealed)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::seal]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.seal
  (self : run.KeyGen) (j : Std.Usize) (dealt : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) pingo.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let s ← store.Setup.kem self.s j
  let z ← run.KeyGen.draw 32#usize self 2#u8 j
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let o ← pingo.ext.encaps s a
  let r ← core.option.Option.ok_or o pingo.Abort.Refused
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (ct1, ss) := val
    let s1 ← lift (Array.to_slice self.own)
    let s2 := alloc.vec.Vec.deref ct1
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) ss
    let x ←
      run.keyed (Rust.toStr "glaze/key-pad") self.s.did
        (Array.make 2#usize [ self.i, j ]) s1 s2 a1
    let pad ← mldsa.keccak.Xof.finish x
    let s3 := alloc.vec.Vec.deref ct1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
    let «from» := alloc.vec.Vec.len out1
    let sealed := Array.repeat 32#usize 0#u8
    let i := Slice.len dealt
    let out2 ←
      run.KeyGen.seal_loop { start := 0#usize, «end» := i } self.held
        self.seeds j dealt out1 pad sealed
    let s4 ← lift (Array.to_slice self.own)
    let s5 := alloc.vec.Vec.deref ct1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) ss
    let x1 ←
      run.keyed (Rust.toStr "glaze/key-tag") self.s.did
        (Array.make 2#usize [ self.i, j ]) s4 s5 a2
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out2 { start := «from» }
    let tag ← mldsa.keccak.Xof.with x1 s6
    let a3 ← mldsa.keccak.Xof.digest32 tag
    let s7 ← lift (Array.to_slice a3)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s7
    ok (core.result.Result.Ok val, out3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize)))
        (core.convert.FromSame pingo.Abort) residual
    ok (r1, out)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::begin]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.begin_loop0.body
  (i : Std.Usize) (c : class.Class) (a : Array Std.U8 64#usize)
  (i1 : Std.Usize) (p : glaze_proof.params.Params) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (val : alloc.vec.Vec (Std.U32 × Std.U8))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z4 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (val1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val1)
  | some «at» =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealt «at»
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealt «at»
    let drawn1 ←
      run.KeyGen.draw 32#usize
        {
          s := { «class» := c, did := a, few := i1, proof := p, keys := v },
          i,
          round := 1#u8,
          kem := z,
          run := z1,
          signer := z2,
          held := val,
          seeds := val1,
          sent := v1,
          roots := z3,
          own := a1,
          listed := v2,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z4,
          entries := z5,
          opening := z6,
          guard := z7
        } 1#u8 i2
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) val1
    let i3 ← 32#usize * x
    let i4 ← 32#usize * x
    let i5 ← i4 + 32#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v3 { start := i3, «end» := i5 }
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) drawn1
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v4 := index_mut_back s2
    let val2 := deref_mut_back v4
    ok (cont (iter1, val2))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::begin]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.begin_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (c : class.Class)
  (a : Array Std.U8 64#usize) (i1 : Std.Usize) (p : glaze_proof.params.Params)
  (v : alloc.vec.Vec Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (val : alloc.vec.Vec (Std.U32 × Std.U8))
  (val1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z4 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, val2) => run.KeyGen.begin_loop0.body i c a i1 p v z z1 z2 val
      v1 z3 a1 v2 a2 a3 a4 z4 z5 z6 z7 dealt iter1 val2)
    (iter, val1)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::begin]: loop body 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.begin_loop1.body
  (i : Std.Usize) (c : class.Class) (a : Array Std.U8 64#usize)
  (i1 : Std.Usize) (p : glaze_proof.params.Params) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v1 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize)))) ×
    (alloc.vec.Vec Std.U8)) (core.result.Result (run.KeyGen × (alloc.vec.Vec
    Std.U8)) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok
      ({
         s := { «class» := c, did := a, few := i1, proof := p, keys := v },
         i,
         round := 1#u8,
         kem := z,
         run := z1,
         signer := z2,
         held := v1,
         seeds := z3,
         sent := v3,
         roots := z4,
         own := a1,
         listed := v2,
         sid := a2,
         salt := a3,
         rho := a4,
         expected := z5,
         entries := z6,
         opening := z7,
         guard := z8
       }, out)))
  | some a5 =>
    let i2 ←
      run.KeyGen.other
        {
          s := { «class» := c, did := a, few := i1, proof := p, keys := v },
          i,
          round := 1#u8,
          kem := z,
          run := z1,
          signer := z2,
          held := v1,
          seeds := z3,
          sent := v3,
          roots := z4,
          own := a1,
          listed := v2,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z5,
          entries := z6,
          opening := z7,
          guard := z8
        } a5
    let s := alloc.vec.Vec.deref dealt
    let (r, out1) ←
      run.KeyGen.seal
        {
          s := { «class» := c, did := a, few := i1, proof := p, keys := v },
          i,
          round := 1#u8,
          kem := z,
          run := z1,
          signer := z2,
          held := v1,
          seeds := z3,
          sent := v3,
          roots := z4,
          own := a1,
          listed := v2,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z5,
          entries := z6,
          opening := z7,
          guard := z8
        } i2 s out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v4 ← alloc.vec.Vec.push v3 val
      ok (cont (iter1, v4, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (run.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
      ok (done r1)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::begin]: loop 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.begin_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (c : class.Class)
  (a : Array Std.U8 64#usize) (i1 : Std.Usize) (p : glaze_proof.params.Params)
  (v : alloc.vec.Vec Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v1 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (core.result.Result (run.KeyGen × (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  loop
    (fun (iter1, v4, out1) => run.KeyGen.begin_loop1.body i c a i1 p v z z1 z2
      v1 z3 z4 a1 v3 a2 a3 a4 z5 z6 z7 z8 dealt iter1 v4 out1)
    (iter, v2, out)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::begin]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.begin
  (s : store.Setup) (seed : Array Std.U8 64#usize) (i : Std.Usize)
  (count : Std.U32) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (run.KeyGen × (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let n ← class.Class.n s.class
  let m ← class.Class.m s.class
  if i >= n
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let s1 ← store.Setup.both s i
    let b ← store.enrolled seed s1
    if b
    then
      let a := Array.repeat 64#usize 0#u8
      let s2 ← lift (Array.to_slice fresh)
      let s3 ← lift (Array.to_slice a)
      let b1 ← same s2 s3
      if b1
      then ok (core.result.Result.Err pingo.Abort.Refused)
      else
        let s4 ← lift (Array.to_slice fresh)
        let s5 ← lift (Array.to_slice seed)
        let b2 ← same s4 s5
        if b2
        then ok (core.result.Result.Err pingo.Abort.Refused)
        else
          if count = 0#u32
          then ok (core.result.Result.Err pingo.Abort.Refused)
          else
            let i1 ← run.RUNS
            if count > i1
            then ok (core.result.Result.Err pingo.Abort.Refused)
            else
              let r ← run.holdings n m i
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let s6 ← lift (Array.to_slice seed)
                let s7 ← lift (Array.to_slice s.did)
                let a1 ← number i
                let s8 ← lift (Array.to_slice a1)
                let a2 ← lift (core.num.U32.to_le_bytes count)
                let s9 ← lift (Array.to_slice a2)
                let s10 ← lift (Array.to_slice fresh)
                let s11 ←
                  lift (Array.to_slice
                    (Array.make 5#usize [ s6, s7, s8, s9, s10 ]))
                let x ← hash (Rust.toStr "glaze/key-run") s11
                let z ← secret 64#usize x
                let z1 ← store.kem_seed seed
                let z2 ← store.identity_seed seed
                let a3 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    z2
                let a4 := Array.repeat 32#usize 0#u8
                let z3 ←
                  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
                    (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
                    (Array.make 2#usize [ a3, a4 ])
                let i2 := alloc.vec.Vec.len val
                let i3 ← 32#usize * i2
                let r1 ←
                  room core.clone.CloneU8 (zeroize.Zeroize.Blanket
                    U8.Insts.ZeroizeDefaultIsZeroes) i3 0#u8
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let i4 ← n - 1#usize
                  let v :=
                    alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U8) ×
                      (zeroize.Zeroizing (Array Std.U8 32#usize))) i4
                  let i5 ← n - 1#usize
                  let v1 :=
                    alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i5
                  let z4 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes))) v1
                  let i6 ← n - 1#usize
                  let i7 ← 32#usize * i6
                  let v2 := alloc.vec.Vec.with_capacity Std.U8 i7
                  let z5 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) v2
                  let z6 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) (alloc.vec.Vec.new
                      Std.U8)
                  let z7 ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) (alloc.vec.Vec.new
                      Std.U8)
                  let a5 := Array.repeat 32#usize 0#u8
                  let z8 ←
                    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) a5
                  let a6 := Array.repeat 64#usize 0#u8
                  let a7 := Array.repeat 64#usize 0#u8
                  let a8 := Array.repeat 64#usize 0#u8
                  let a9 := Array.repeat 32#usize 0#u8
                  let z9 ←
                    run.KeyGen.draw 32#usize
                      {
                        s,
                        i,
                        round := 1#u8,
                        kem := z1,
                        run := z,
                        signer := z3,
                        held := val,
                        seeds := val1,
                        sent := v,
                        roots := z4,
                        own := a6,
                        listed := (alloc.vec.Vec.new Std.U8),
                        sid := a7,
                        salt := a8,
                        rho := a9,
                        expected := z5,
                        entries := z6,
                        opening := z7,
                        guard := z8
                      } 4#u8 0#usize
                  let a10 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (Array.Insts.ZeroizeZeroize 32#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) z9
                  let (a11, deref_mut_back) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (Array.Insts.ZeroizeZeroize 2#usize
                      (Array.Insts.ZeroizeZeroize 32#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes))) z3
                  let a12 ← Array.update a11 1#usize a10
                  let z10 := deref_mut_back a12
                  let coin ←
                    run.KeyGen.draw 64#usize
                      {
                        s,
                        i,
                        round := 1#u8,
                        kem := z1,
                        run := z,
                        signer := z10,
                        held := val,
                        seeds := val1,
                        sent := v,
                        roots := z4,
                        own := a6,
                        listed := (alloc.vec.Vec.new Std.U8),
                        sid := a7,
                        salt := a8,
                        rho := a9,
                        expected := z5,
                        entries := z6,
                        opening := z7,
                        guard := z8
                      } 0#u8 0#usize
                  let s12 ← lift (Array.to_slice s.did)
                  let a13 ← number i
                  let s13 ← lift (Array.to_slice a13)
                  let a14 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) coin
                  let s14 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a14
                      ()
                  let s15 ←
                    lift (Array.to_slice
                      (Array.make 3#usize [ s12, s13, s14 ]))
                  let x1 ← hash (Rust.toStr "glaze/key-coin") s15
                  let a15 ← mldsa.keccak.Xof.digest64 x1
                  let a16 ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a15
                  let s16 := alloc.vec.Vec.deref val
                  let dealt ← run.dealt_by s16 i
                  let i8 := alloc.vec.Vec.len dealt
                  let z11 ←
                    run.KeyGen.begin_loop0 { start := 0#usize, «end» := i8 } i
                      s.class s.did s.few s.proof s.keys z1 z z10 val val1 v z4
                      a16 (alloc.vec.Vec.new Std.U8) a7 a8 a9 z5 z6 z7 z8 dealt
                  let i9 ← n - 1#usize
                  let i10 ← pingo.ext.KEM + 32#usize
                  let i11 ← i9 * i10
                  let i12 ← 64#usize + i11
                  let i13 ← m - 1#usize
                  let i14 ← 32#usize * i13
                  let i15 := alloc.vec.Vec.len dealt
                  let i16 ← i14 * i15
                  let i17 ← i12 + i16
                  let r2 ← space Std.U8 i17
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let s17 ← lift (Array.to_slice a16)
                    let val3 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val2
                        s17
                    let i18 ← n - 1#usize
                    run.KeyGen.begin_loop1 { start := 0#usize, «end» := i18 } i
                      s.class s.did s.few s.proof s.keys z1 z z10 val z11 v z4
                      a16 (alloc.vec.Vec.new Std.U8) a7 a8 a9 z5 z6 z7 z8 dealt
                      val3
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (run.KeyGen × (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame pingo.Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (run.KeyGen × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame pingo.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (run.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                  pingo.Abort) residual
    else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::start]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.start
  (seed : Array Std.U8 64#usize) (i : Std.Usize) (description : Slice Std.U8)
  (count : Std.U32) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (run.KeyGen × (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let r ← store.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    run.KeyGen.begin val seed i count fresh
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (run.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::pair_key]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.pair_key
  (self : run.KeyGen) (kid : Array Std.U8 64#usize) (a : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let i ← 1#u32 <<< a
  let i1 ← sets.with self.i i
  let pair ← named i1
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice pair)
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.roots
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v a
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let x ← hash (Rust.toStr "glaze/key-pair") s3
  secret 32#usize x

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::waiting]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.waiting
  (self : run.KeyGen) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.roots
  let s := alloc.vec.Vec.deref v
  let s1 ← core.slice.SliceArray.as_flattened s
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let s2 := alloc.vec.Vec.deref v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.entries
  let s3 := alloc.vec.Vec.deref v2
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let x ← hash (Rust.toStr "glaze/key-guard") s4
  secret 32#usize x

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::certify]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.certify_loop.body
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (p : glaze_proof.params.Params) (v3 : alloc.vec.Vec Std.U8)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v4 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (kid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (stored : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done stored)
  | some a5 =>
    let (v7, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) stored
    let z9 ←
      run.KeyGen.pair_key
        {
          s :=
            {
              «class» :=
                { list := l, rows := v, sizes := v1, levels := v2, centre := o
                },
              did := a,
              few := i,
              proof := p,
              keys := v3
            },
          i := i1,
          round := i2,
          kem := z,
          run := z1,
          signer := z2,
          held := v4,
          seeds := z3,
          sent := v5,
          roots := z4,
          own := a1,
          listed := v6,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z5,
          entries := z6,
          opening := z7,
          guard := z8
        } kid a5
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z9
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let v8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v7 s
    let stored1 := deref_mut_back v8
    ok (cont (iter1, stored1))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::certify]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.certify_loop
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (v : alloc.vec.Vec glaze.params.Row) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (p : glaze_proof.params.Params) (v3 : alloc.vec.Vec Std.U8)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v4 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (kid : Array Std.U8 64#usize)
  (stored : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, stored1) => run.KeyGen.certify_loop.body l v v1 v2 o a i p v3
      i1 i2 z z1 z2 v4 z3 v5 z4 a1 v6 a2 a3 a4 z5 z6 z7 z8 kid iter1 stored1)
    (iter, stored)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::certify]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.certify
  (self : run.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result run.Next pingo.Abort)
  := do
  let s := alloc.vec.Vec.deref self.listed
  let r ← run.record self.s self.sid (self.rho, self.salt) s msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← class.Class.n self.s.class
    let z ← run.KeyGen.waiting self
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.guard
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let b ← same s1 s2
    if b
    then
      let s3 := alloc.vec.Vec.deref val
      let kid ← store.kid s3
      let s4 ← glaze.list.List.impl.sets self.s.class.list
      let b1 ← core.slice.Slice.is_empty s4
      let seeds ←
        if b1
        then
          do
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
          ok (alloc.vec.Vec.len v)
        else ok 0#usize
      let i := alloc.vec.Vec.len val
      let i1 ← 2#usize + i
      let i2 ← 32#usize * n
      let i3 ← i1 + i2
      let i4 ← i3 + seeds
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.entries
      let i5 := alloc.vec.Vec.len v
      let length ← i4 + i5
      let r1 ← space Std.U8 length
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let stored ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored
        let a2 ← number self.i
        let s5 ← lift (Array.to_slice a2)
        let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s5
        let stored1 := deref_mut_back v2
        let (v3, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored1
        let s6 := alloc.vec.Vec.deref val
        let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s6
        let i6 ← n - 1#usize
        let stored2 := deref_mut_back1 v4
        let stored3 ←
          run.KeyGen.certify_loop { start := 0#usize, «end» := i6 }
            self.s.class.list self.s.class.rows self.s.class.sizes
            self.s.class.levels self.s.class.centre self.s.did self.s.few
            self.s.proof self.s.keys self.i self.round self.kem self.run
            self.signer self.held self.seeds self.sent self.roots self.own
            self.listed self.sid self.salt self.rho self.expected self.entries
            self.opening self.guard kid stored2
        let (v5, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored3
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
        let s7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) v6 { «end» := seeds }
        let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s7
        let stored4 := deref_mut_back2 v7
        let (v8, deref_mut_back3) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored4
        let v9 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.entries
        let s8 := alloc.vec.Vec.deref v9
        let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s8
        let stored5 := deref_mut_back3 v10
        let v11 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored5
        let i7 := alloc.vec.Vec.len val
        let i8 ← 2#usize + i7
        let s9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) v11 { start := i8 }
        let tag ← store.tag kid self.i s9
        let (v12, deref_mut_back4) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored5
        let a3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) tag
        let s10 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
        let v13 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v12 s10
        let text ← store.certifies kid self.i
        let a4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.signer
        let a5 ← Array.index_usize a4 0#usize
        let s11 := alloc.vec.Vec.deref text
        let a6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.signer
        let a7 ← Array.index_usize a6 1#usize
        let o ← pingo.ext.sign a5 store.CONTEXT s11 a7
        let r2 ← core.option.Option.ok_or o pingo.Abort.Own
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let stored6 := deref_mut_back4 v13
          ok (core.result.Result.Ok (run.Next.Certify val stored6 val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            run.Next (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          run.Next (core.convert.FromSame pingo.Abort) residual
    else ok (core.result.Result.Err pingo.Abort.Own)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      run.Next (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::list]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.list
  (self : run.KeyGen) (r : pingo.wire.Reader) :
  Result ((core.result.Result Unit pingo.Abort) × run.KeyGen ×
    pingo.wire.Reader)
  := do
  let i ← class.Class.n self.s.class
  let i1 ← 64#usize * i
  let (r1, r2) ← pingo.wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    let i2 ← 64#usize * self.i
    let i3 ← 64#usize * self.i
    let i4 ← i3 + 64#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i2, «end» := i4 }
    let b ←
      Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s self.own
    if b
    then ok (core.result.Result.Ok (), { self with listed := v }, r2)
    else
      ok (core.result.Result.Err pingo.Abort.Refused,
        { self with listed := v }, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, self, r2)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::open]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.open
  (self : run.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) × run.KeyGen)
  := do
  let r ← pingo.wire.Reader.new msg
  let (r1, self1, r2) ← run.KeyGen.list self r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self1.expected
    let i := alloc.vec.Vec.len v
    let (r3, r4) ← pingo.wire.Reader.take r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r5 ← pingo.wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self1.expected
        let s := alloc.vec.Vec.deref v1
        let b ← same s val
        if b
        then
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) self1.opening
          let s1 := alloc.vec.Vec.deref v2
          let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          ok (core.result.Result.Ok v3, self1)
        else ok (core.result.Result.Err pingo.Abort.Test, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r6, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r5, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r3, self1)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::mask]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.mask_loop.body
  (i : Std.Usize) (a : Std.Usize) (part : Slice (Array Std.U32 256#usize))
  (mask : mldsa.keccak.Stream) (c : Std.Usize) :
  Result (ControlFlow ((Slice (Array Std.U32 256#usize)) × mldsa.keccak.Stream
    × Std.Usize) (Slice (Array Std.U32 256#usize)))
  := do
  let i1 := Slice.len part
  let i2 ← 256#usize * i1
  if c < i2
  then
    let (i3, mask1) ← mldsa.keccak.Stream.byte mask
    let i4 ← lift (UScalar.cast .U32 i3)
    let (i5, mask2) ← mldsa.keccak.Stream.byte mask1
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let low ← lift (i4 ||| i7)
    let (i8, mask3) ← mldsa.keccak.Stream.byte mask2
    let i9 ← lift (UScalar.cast .U32 i8)
    let i10 ← lift (i9 &&& 127#u32)
    let i11 ← i10 <<< 16#i32
    let x ← lift (low ||| i11)
    let b ← ct.open core.core.marker.CopyBool (x < mldsa.ring.Q)
    if b
    then
      let i12 ← c / 256#usize
      let i13 ← c % 256#usize
      let a1 ← Slice.index_usize part i12
      let y ← Array.index_usize a1 i13
      let i14 ← if a >= i
                then mldsa.ring.add y x
                else mldsa.ring.sub y x
      let i15 ← c / 256#usize
      let i16 ← c % 256#usize
      let (a2, index_mut_back) ← Slice.index_mut_usize part i15
      let a3 ← Array.update a2 i16 i14
      let c1 ← c + 1#usize
      let s := index_mut_back a3
      ok (cont (s, mask3, c1))
    else ok (cont (part, mask3, c))
  else ok (done part)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::mask]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.mask_loop
  (i : Std.Usize) (a : Std.Usize) (part : Slice (Array Std.U32 256#usize))
  (mask : mldsa.keccak.Stream) (c : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (part1, mask1, c1) => run.KeyGen.mask_loop.body i a part1 mask1 c1)
    (part, mask, c)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::mask]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.mask
  (self : run.KeyGen) (a : Std.Usize) (part : Slice (Array Std.U32 256#usize))
  :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i ← 1#u32 <<< a
  let i1 ← sets.with self.i i
  let pair ← named i1
  let s ← lift (Array.to_slice self.salt)
  let s1 ← lift (Array.to_slice pair)
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.roots
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v a
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let x ← hash (Rust.toStr "glaze/key-mask") s3
  let mask ← mldsa.keccak.Xof.finish x
  run.KeyGen.mask_loop self.i a part mask 0#usize

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::recentre]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.recentre_loop0.body
  (noise : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (part : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some j =>
    let (a, index_mut_back) ← Slice.index_mut_usize part j
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        noise
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v j
    let a2 ← mldsa.ring.lifted a1
    let a3 ← mldsa.ring.add_assign a a2
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::recentre]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.recentre_loop0
  (iter : core.ops.range.Range Std.Usize)
  (part : Slice (Array Std.U32 256#usize))
  (noise : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, part1) => run.KeyGen.recentre_loop0.body noise iter1 part1)
    (iter, part)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::recentre]: loop body 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.recentre_loop1.body
  (c : class.Class) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (p : glaze_proof.params.Params) (v : alloc.vec.Vec Std.U8) (i1 : Std.Usize)
  (i2 : Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v1 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (part : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some a5 =>
    let part1 ←
      run.KeyGen.mask
        {
          s := { «class» := c, did := a, few := i, proof := p, keys := v },
          i := i1,
          round := i2,
          kem := z,
          run := z1,
          signer := z2,
          held := v1,
          seeds := z3,
          sent := v2,
          roots := z4,
          own := a1,
          listed := v3,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z5,
          entries := z6,
          opening := z7,
          guard := z8
        } a5 part
    ok (cont (iter1, part1))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::recentre]: loop 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.recentre_loop1
  (iter : core.ops.range.Range Std.Usize) (c : class.Class)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (p : glaze_proof.params.Params)
  (v : alloc.vec.Vec Std.U8) (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v1 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (part : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, part1) => run.KeyGen.recentre_loop1.body c a i p v i1 i2 z z1
      z2 v1 z3 v2 z4 a1 v3 a2 a3 a4 z5 z6 z7 z8 iter1 part1)
    (iter, part)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::recentre]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.recentre
  (self : run.KeyGen) (v : Array Std.U64 2#usize)
  (part : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U32
    256#usize)))
  := do
  let key ← run.KeyGen.draw 64#usize self 5#u8 0#usize
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) key
  let o ← draws.centre self.s.class v self.salt self.i a
  let r ← core.option.Option.ok_or o pingo.Abort.Own
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len part
    let part1 ←
      run.KeyGen.recentre_loop0 { start := 0#usize, «end» := i } part val
    let i1 ← class.Class.n self.s.class
    let i2 ← i1 - 1#usize
    let part2 ←
      run.KeyGen.recentre_loop1 { start := 0#usize, «end» := i2 } self.s.class
        self.s.did self.s.few self.s.proof self.s.keys self.i self.round
        self.kem self.run self.signer self.held self.seeds self.sent 
        self.roots self.own self.listed self.sid self.salt self.rho
        self.expected self.entries self.opening self.guard part1
    ok (core.result.Result.Ok (), part2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r1, part)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::contribution]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.contribution_loop.body
  (carried : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (lifted : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some j =>
    let a ← Slice.index_usize carried j
    let a1 ← glaze.fips.reduce a
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        lifted
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v j
    let v1 := index_mut_back a1
    let lifted1 := deref_mut_back v1
    ok (cont (iter1, lifted1))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::contribution]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.contribution_loop
  (iter : core.ops.range.Range Std.Usize)
  (carried : Slice (Array Std.I64 256#usize))
  (lifted : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, lifted1) => run.KeyGen.contribution_loop.body carried iter1
      lifted1)
    (iter, lifted)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::contribution]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.contribution
  (self : run.KeyGen) (carried : Slice (Array Std.I64 256#usize)) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  let polys ← class.Class.polys self.s.class
  let i ← store.Setup.opened self.s
  let i1 ← store.PACKED * i
  let i2 ← i1 + 32#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let a := Array.repeat 256#usize 0#u32
  let i3 ← 2#usize * polys
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i3
  let lifted ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let i4 ← 2#usize * polys
  let lifted1 ←
    run.KeyGen.contribution_loop { start := 0#usize, «end» := i4 } carried
      lifted
  match self.s.class.centre with
  | none =>
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        lifted1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (Array Std.U32 256#usize)) v2 { start := polys }
    let z ← run.image self.s self.rho s
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z
    let s1 := alloc.vec.Vec.deref v3
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v5 ← store.pack s1 v4
    let fresh ← run.KeyGen.draw 32#usize self 3#u8 0#usize
    let out1 := deref_mut_back v5
    let (v6, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) fresh
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s2
    let out2 := deref_mut_back1 v7
    ok (core.result.Result.Ok out2)
  | some v2 =>
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        lifted1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        (Array Std.U32 256#usize)) v3 { «end» := polys }
    let (r, s1) ← run.KeyGen.recentre self v2 s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v4 := index_mut_back s1
      let lifted2 := deref_mut_back v4
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) lifted2
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          (Array Std.U32 256#usize)) v5 { «end» := polys }
      let (v6, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out
      let v7 ← store.pack s2 v6
      let v8 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) lifted2
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          (Array Std.U32 256#usize)) v8 { start := polys }
      let z ← run.image self.s self.rho s3
      let v9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) z
      let s4 := alloc.vec.Vec.deref v9
      let out1 := deref_mut_back1 v7
      let (v10, deref_mut_back2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out1
      let v11 ← store.pack s4 v10
      let fresh ← run.KeyGen.draw 32#usize self 3#u8 0#usize
      let out2 := deref_mut_back2 v11
      let (v12, deref_mut_back3) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out2
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) fresh
      let s5 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let v13 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v12 s5
      let out3 := deref_mut_back3 v13
      ok (core.result.Result.Ok out3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::again]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.again
  (self : run.KeyGen) (common : Slice (Array Std.I32 256#usize)) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let source ← draws.Source.new self.s.class self.sid self.salt self.i
  let i ← class.Class.polys self.s.class
  let a := Array.repeat 256#usize 0#i32
  let r ←
    room (core.clone.CloneArray 256#usize core.clone.CloneI32)
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes)) i a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← draws.Source.scratch source
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
      let s := alloc.vec.Vec.deref v
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ 0#u32 ]))
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) val
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let (good, _, s3) ← draws.Source.draw source s 0#usize s1 val1 s2
      let i1 := Slice.len common
      let v2 := deref_mut_back1 s3
      let val2 := deref_mut_back v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) val2
      let i2 := alloc.vec.Vec.len v3
      let i3 ← i1 - i2
      let last ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I32
          256#usize)) common { start := i3 }
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))) val2
      let s4 := alloc.vec.Vec.deref v4
      let z ← drawn self.salt self.i s4
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s5 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let z1 ← drawn self.salt self.i last
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z1
      let s6 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let equal ← same s5 s6
      if good
      then
        if equal
        then ok (core.result.Result.Ok ())
        else ok (core.result.Result.Err pingo.Abort.Own)
      else ok (core.result.Result.Err pingo.Abort.Own)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::digest_of]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.digest_of
  (self : run.KeyGen) (totals : rests.Totals) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
      totals.common
  let s := alloc.vec.Vec.deref v
  let z ← drawn self.salt self.i s
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 ← lift (Array.to_slice a)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::check]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.check_loop.body
  (made : rests.Direct) (iter : core.ops.range.Range Std.Usize)
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some x =>
    let s ← rests.Direct.share made x
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) entries
    let v1 ← store.pack_long s v
    let s1 ← rests.Direct.rest made x
    let entries1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) entries1
    let v3 ← store.pack_long s1 v2
    let entries2 := deref_mut_back1 v3
    ok (cont (iter1, entries2))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::check]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.check_loop
  (iter : core.ops.range.Range Std.Usize) (made : rests.Direct)
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, entries1) => run.KeyGen.check_loop.body made iter1 entries1)
    (iter, entries)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::check]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.check
  {W : Type} (WorkersInst : Workers W) (self : run.KeyGen) (workers : W) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    rests.Totals) pingo.Abort)
  := do
  let source ← draws.Source.new self.s.class self.sid self.salt self.i
  let s ← glaze.list.List.impl.sets self.s.class.list
  let b ← core.slice.Slice.is_empty s
  if ¬ b
  then
    let asked ← class.Class.own_sets self.s.class self.i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref asked
    let r ← rests.direct WorkersInst source s1 s2 workers
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s3 := alloc.vec.Vec.deref asked
      let r1 ← rests.check WorkersInst self.s.class s3 val workers
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i ← 2#usize * store.PACKED
        let i1 ← class.Class.polys self.s.class
        let i2 ← i * i1
        let i3 := alloc.vec.Vec.len asked
        let i4 ← i2 * i3
        let r2 ← space Std.U8 i4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let entries ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
          let i5 := alloc.vec.Vec.len asked
          let entries1 ←
            run.KeyGen.check_loop { start := 0#usize, «end» := i5 } val entries
          ok (core.result.Result.Ok (entries1, val.totals))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × rests.Totals)
            (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × rests.Totals)
          (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × rests.Totals)
        (core.convert.FromSame pingo.Abort) residual
  else
    let i ← class.Class.own_count self.s.class
    if i > self.s.few
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
      let s1 := alloc.vec.Vec.deref v
      let r ← rests.all WorkersInst source s1 workers
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← rests.All.check WorkersInst val self.s.class workers
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let z ← run.KeyGen.digest_of self val.totals
          ok (core.result.Result.Ok (z, val.totals))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × rests.Totals)
            (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × rests.Totals)
          (core.convert.FromSame pingo.Abort) residual
    else
      let asked ← class.Class.all_sets self.s.class self.i
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
      let s1 := alloc.vec.Vec.deref v
      let s2 := alloc.vec.Vec.deref asked
      let r ← rests.once WorkersInst source s1 s2 workers
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s3 := alloc.vec.Vec.deref asked
        let r1 ← rests.check WorkersInst self.s.class s3 val workers
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let z ← run.KeyGen.digest_of self val.totals
          ok (core.result.Result.Ok (z, val.totals))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × rests.Totals)
            (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × rests.Totals)
          (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::agree]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.agree
  (self : run.KeyGen) (ends : Array Std.Usize 2#usize) (a : Std.Usize)
  (sums : Slice (Array Std.I32 256#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice self.salt)
  let i ← Array.index_usize ends 0#usize
  let a1 ← number i
  let s1 ← lift (Array.to_slice a1)
  let i1 ← Array.index_usize ends 1#usize
  let a2 ← number i1
  let s2 ← lift (Array.to_slice a2)
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.roots
  let a3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v a
  let s3 ← lift (Array.to_slice a3)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let x ← hash (Rust.toStr "glaze/key-agree") s4
  let x1 ← absorb_sums x sums
  secret 32#usize x1

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::same_of]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.same_of
  (self : run.KeyGen) (ends : Array Std.Usize 2#usize) (a : Std.Usize)
  (link : ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
  32#usize)))) :
  Result mldsa.keccak.Xof
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let (v, z) := link
  let s1 := alloc.vec.Vec.deref v
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let x ← run.keyed (Rust.toStr "glaze/key-same") self.sid ends s s1 a1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.roots
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v1 a
  let s2 ← lift (Array.to_slice a2)
  mldsa.keccak.Xof.with x s2

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::roots_agree]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.roots_agree_loop.body
  (c : class.Class) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (p : glaze_proof.params.Params) (v : alloc.vec.Vec Std.U8) (i1 : Std.Usize)
  (i2 : Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v1 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize)) (sames : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some a5 =>
    let i3 ←
      run.KeyGen.other
        {
          s := { «class» := c, did := a, few := i, proof := p, keys := v },
          i := i1,
          round := i2,
          kem := z,
          run := z1,
          signer := z2,
          held := v1,
          seeds := z3,
          sent := v2,
          roots := z4,
          own := a1,
          listed := v3,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z5,
          entries := z6,
          opening := z7,
          guard := z8
        } a5
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
        v2 a5
    let x ←
      run.KeyGen.same_of
        {
          s := { «class» := c, did := a, few := i, proof := p, keys := v },
          i := i1,
          round := i2,
          kem := z,
          run := z1,
          signer := z2,
          held := v1,
          seeds := z3,
          sent := v2,
          roots := z4,
          own := a1,
          listed := v3,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z5,
          entries := z6,
          opening := z7,
          guard := z8
        } (Array.make 2#usize [ i3, i1 ]) a5 p1
    let z9 ← secret 32#usize x
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z9
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let i4 ← 32#usize * a5
    let i5 ← 32#usize * a5
    let i6 ← i5 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sames { start := i4, «end» := i6 }
    let b ← same s s1
    if b
    then ok (cont iter1)
    else ok (done false)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::roots_agree]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.roots_agree_loop
  (iter : core.ops.range.Range Std.Usize) (c : class.Class)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (p : glaze_proof.params.Params)
  (v : alloc.vec.Vec Std.U8) (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v1 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize)) (sames : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => run.KeyGen.roots_agree_loop.body c a i p v i1 i2 z z1 z2 v1
      z3 v2 z4 a1 v3 a2 a3 a4 z5 z6 z7 z8 sames iter1)
    iter

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::roots_agree]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.roots_agree
  (self : run.KeyGen) (sames : Slice Std.U8) : Result Bool := do
  let i ← class.Class.n self.s.class
  let i1 ← i - 1#usize
  run.KeyGen.roots_agree_loop { start := 0#usize, «end» := i1 } self.s.class
    self.s.did self.s.few self.s.proof self.s.keys self.i self.round 
    self.kem self.run self.signer self.held self.seeds self.sent self.roots
    self.own self.listed self.sid self.salt self.rho self.expected self.entries
    self.opening self.guard sames

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::coins_open]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.coins_open_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8) (coins : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let s ← lift (Array.to_slice a)
    let a1 ← number j
    let s1 ← lift (Array.to_slice a1)
    let i ← 64#usize * j
    let i1 ← 64#usize * j
    let i2 ← i1 + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) coins { start := i, «end» := i2 }
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let cm ← hash (Rust.toStr "glaze/key-coin") s3
    let a2 ← mldsa.keccak.Xof.digest64 cm
    let i3 ← 64#usize * j
    let i4 ← 64#usize * j
    let i5 ← i4 + 64#usize
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i3, «end» := i5 }
    let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 a2 s4
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::coins_open]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.coins_open_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (coins : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => run.KeyGen.coins_open_loop.body a v coins iter1)
    iter

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::coins_open]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.coins_open
  (self : run.KeyGen) (coins : Slice Std.U8) : Result Bool := do
  let i ← class.Class.n self.s.class
  run.KeyGen.coins_open_loop { start := 0#usize, «end» := i } self.s.did
    self.listed coins

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::commit]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.commit_loop.body
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (p : glaze_proof.params.Params) (v3 : alloc.vec.Vec Std.U8)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v4 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (val : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z5 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (polys : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (z7, out))
  | some a5 =>
    let other ←
      run.KeyGen.other
        {
          s :=
            {
              «class» :=
                { list := l, rows := v, sizes := v1, levels := v2, centre := o
                },
              did := a,
              few := i,
              proof := p,
              keys := v3
            },
          i := i1,
          round := i2,
          kem := z,
          run := z1,
          signer := z2,
          held := v4,
          seeds := z3,
          sent := v5,
          roots := z4,
          own := a1,
          listed := v6,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z7,
          entries,
          opening := val,
          guard := z5
        } a5
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        z6
    let i3 ← a5 * polys
    let i4 ← a5 + 1#usize
    let i5 ← i4 * polys
    let sums ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I32 256#usize)) v7 { start := i3, «end» := i5 }
    let z8 ←
      run.KeyGen.agree
        {
          s :=
            {
              «class» :=
                { list := l, rows := v, sizes := v1, levels := v2, centre := o
                },
              did := a,
              few := i,
              proof := p,
              keys := v3
            },
          i := i1,
          round := i2,
          kem := z,
          run := z1,
          signer := z2,
          held := v4,
          seeds := z3,
          sent := v5,
          roots := z4,
          own := a1,
          listed := v6,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z7,
          entries,
          opening := val,
          guard := z5
        } (Array.make 2#usize [ i1, other ]) a5 sums
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z8
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let back ←
      run.KeyGen.agree
        {
          s :=
            {
              «class» :=
                { list := l, rows := v, sizes := v1, levels := v2, centre := o
                },
              did := a,
              few := i,
              proof := p,
              keys := v3
            },
          i := i1,
          round := i2,
          kem := z,
          run := z1,
          signer := z2,
          held := v4,
          seeds := z3,
          sent := v5,
          roots := z4,
          own := a1,
          listed := v6,
          sid := a2,
          salt := a3,
          rho := a4,
          expected := z7,
          entries,
          opening := val,
          guard := z5
        } (Array.make 2#usize [ other, i1 ]) a5 sums
    let (v8, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z7
    let a7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) back
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a7 ()
    let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s1
    let z9 := deref_mut_back v9
    ok (cont (iter1, z9, out1))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::commit]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.commit_loop
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (v : alloc.vec.Vec glaze.params.Row) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (p : glaze_proof.params.Params) (v3 : alloc.vec.Vec Std.U8)
  (i1 : Std.Usize) (i2 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v4 : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v6 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (val : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : alloc.vec.Vec Std.U8) (polys : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z8, out1) => run.KeyGen.commit_loop.body l v v1 v2 o a i p v3
      i1 i2 z z1 z2 v4 z3 v5 z4 a1 v6 a2 a3 a4 entries val z6 z7 polys iter1 z8
      out1)
    (iter, z5, out)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::commit]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.commit
  {W : Type} (WorkersInst : Workers W) (self : run.KeyGen) (msg : Slice Std.U8)
  (workers : W) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) × run.KeyGen)
  := do
  let r ← pingo.wire.Reader.new msg
  let n ← class.Class.n self.s.class
  let i ← 64#usize * n
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← n - 1#usize
    let i2 ← 32#usize * i1
    let (r3, r4) ← pingo.wire.Reader.take r2 i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pingo.wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ← run.KeyGen.coins_open self val
        if b
        then
          let b1 ← run.KeyGen.roots_agree self val1
          if b1
          then
            let v ← alloc.vec.Vec.clear Global self.sent
            let (a, a1) ← run.toss self.sid val
            let r6 ←
              run.KeyGen.check WorkersInst
                { self with sent := v, salt := a1, rho := a } workers
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (entries, totals) := val2
              let v1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 256#usize
                  (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
                  totals.common
              let s := alloc.vec.Vec.deref v1
              let r7 ←
                run.KeyGen.again
                  { self with sent := v, salt := a1, rho := a, entries } s
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let v2 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 256#usize
                    (zeroize.Zeroize.Blanket
                    I64.Insts.ZeroizeDefaultIsZeroes))) totals.carried
                let s1 := alloc.vec.Vec.deref v2
                let r8 ←
                  run.KeyGen.contribution
                    { self with sent := v, salt := a1, rho := a, entries } s1
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let z ←
                    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
                      (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) self.run
                  let s2 ← glaze.list.List.impl.sets self.s.class.list
                  let b2 ← core.slice.Slice.is_empty s2
                  let z1 ←
                    if b2
                    then ok self.seeds
                    else
                      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
                  let z2 ←
                    run.KeyGen.waiting
                      {
                        self
                          with
                          run := z,
                          seeds := z1,
                          sent := v,
                          salt := a1,
                          rho := a,
                          entries,
                          opening := val3
                      }
                  let s3 ← lift (Array.to_slice self.sid)
                  let a2 ← number self.i
                  let s4 ← lift (Array.to_slice a2)
                  let v3 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) val3
                  let s5 := alloc.vec.Vec.deref v3
                  let s6 ←
                    lift (Array.to_slice (Array.make 3#usize [ s3, s4, s5 ]))
                  let com ← hash (Rust.toStr "glaze/key-commit") s6
                  let a3 ← mldsa.keccak.Xof.digest64 com
                  let a4 ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a3
                  let i3 ← n - 1#usize
                  let i4 ← 32#usize * i3
                  let i5 ← 64#usize + i4
                  let out := alloc.vec.Vec.with_capacity Std.U8 i5
                  let polys ← class.Class.polys self.s.class
                  let s7 ← lift (Array.to_slice a4)
                  let out1 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
                  let i6 ← n - 1#usize
                  let (z3, out2) ←
                    run.KeyGen.commit_loop { start := 0#usize, «end» := i6 }
                      self.s.class.list self.s.class.rows self.s.class.sizes
                      self.s.class.levels self.s.class.centre self.s.did
                      self.s.few self.s.proof self.s.keys self.i self.round
                      self.kem z self.signer self.held z1 v self.roots a4
                      self.listed self.sid a1 a self.expected entries val3 z2
                      totals.common out1 polys
                  ok (core.result.Result.Ok out2,
                    {
                      self
                        with
                        run := z,
                        seeds := z1,
                        sent := v,
                        own := a4,
                        salt := a1,
                        rho := a,
                        expected := z3,
                        entries,
                        opening := val3,
                        guard := z2
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r9 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      pingo.Abort) residual
                  ok (r9,
                    { self with sent := v, salt := a1, rho := a, entries })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r8, { self with sent := v, salt := a1, rho := a, entries })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                  residual
              ok (r7, { self with sent := v, salt := a1, rho := a })
          else ok (core.result.Result.Err pingo.Abort.Test, self)
        else ok (core.result.Result.Err pingo.Abort.Test, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r6, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r3, self)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::pair_root]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.pair_root
  (self : run.KeyGen) (a : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let i ← class.Class.n self.s.class
  let i1 ← i - 1#usize
  let i2 ← class.Class.m self.s.class
  let i3 ← i2 - 1#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let s := alloc.vec.Vec.deref v
  let i4 ← 1#u32 <<< a
  draws.root self.sid self.i (i1, i3) s i4

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::unseal]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.unseal
  (self : run.KeyGen) (r : pingo.wire.Reader) (j : Std.Usize) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) pingo.Abort) × run.KeyGen × pingo.wire.Reader)
  := do
  let s := alloc.vec.Vec.deref self.held
  let «from» ← run.dealt_by s j
  let (r1, r2) ← pingo.wire.Reader.take r pingo.ext.KEM
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ct1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    let i := alloc.vec.Vec.len «from»
    let i1 ← 32#usize * i
    let (r3, r4) ← pingo.wire.Reader.take r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.kem
      let s1 := alloc.vec.Vec.deref ct1
      let o ← pingo.ext.decaps a s1
      let r5 ← core.option.Option.ok_or o pingo.Abort.Malformed
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i2 ← 64#usize * j
        let i3 ← 64#usize * j
        let i4 ← i3 + 64#usize
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) self.listed { start := i2, «end» := i4 }
        let cm ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        let s3 := alloc.vec.Vec.deref cm
        let s4 := alloc.vec.Vec.deref ct1
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) val2
        let x ←
          run.keyed (Rust.toStr "glaze/key-tag") self.s.did
            (Array.make 2#usize [ j, self.i ]) s3 s4 a1
        let tag ← mldsa.keccak.Xof.with x val1
        let z ← secret 32#usize tag
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let s5 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
        let (r6, r7) ← pingo.wire.Reader.take r4 32#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let b ← same s5 val3
          if b
          then
            let s6 := alloc.vec.Vec.deref cm
            let s7 := alloc.vec.Vec.deref ct1
            let a3 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) val2
            let x1 ←
              run.keyed (Rust.toStr "glaze/key-pad") self.s.did
                (Array.make 2#usize [ j, self.i ]) s6 s7 a3
            let pad ← mldsa.keccak.Xof.finish x1
            let s8 := alloc.vec.Vec.deref «from»
            let (v, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
            let (s9, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
            let (_, s10) ← run.uncover pad val1 s8 s9
            let v1 := deref_mut_back1 s10
            let z1 := deref_mut_back v1
            ok (core.result.Result.Ok (ct1, val2), { self with seeds := z1 },
              r7)
          else ok (core.result.Result.Err pingo.Abort.Test, self, r7)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r8 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
              32#usize))) (core.convert.FromSame pingo.Abort) residual
          ok (r8, self, r7)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
            32#usize))) (core.convert.FromSame pingo.Abort) residual
        ok (r6, self, r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
          32#usize))) (core.convert.FromSame pingo.Abort) residual
      ok (r5, self, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize)))
        (core.convert.FromSame pingo.Abort) residual
    ok (r3, self, r2)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::unseal_all]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.unseal_all_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : run.KeyGen)
  (r : pingo.wire.Reader)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.KeyGen ×
    pingo.wire.Reader × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize))))) ((core.result.Result
    (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
    32#usize)))) pingo.Abort) × run.KeyGen × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok got, self, r))
  | some a =>
    let i ← run.KeyGen.other self a
    let (r1, self1, r2) ← run.KeyGen.unseal self r i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let got1 ← alloc.vec.Vec.push got val
      ok (cont (iter1, self1, r2, got1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
          Std.U8 32#usize)))) (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, self1, r2))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::unseal_all]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.unseal_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.KeyGen)
  (r : pingo.wire.Reader)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result ((core.result.Result (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize)))) pingo.Abort) × run.KeyGen ×
    pingo.wire.Reader)
  := do
  loop
    (fun (iter1, self1, r1, got1) => run.KeyGen.unseal_all_loop.body iter1
      self1 r1 got1)
    (iter, self, r, got)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::unseal_all]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.unseal_all
  (self : run.KeyGen) (r : pingo.wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize)))) pingo.Abort) × run.KeyGen ×
    pingo.wire.Reader)
  := do
  let i ← class.Class.n self.s.class
  let i1 ← i - 1#usize
  let got :=
    alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
      (Array Std.U8 32#usize))) i1
  let i2 ← class.Class.n self.s.class
  let i3 ← i2 - 1#usize
  run.KeyGen.unseal_all_loop { start := 0#usize, «end» := i3 } self r got

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::compare]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.KeyGen.compare_loop.body
  (s : store.Setup) (i : Std.Usize) (i1 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize) (z4 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (Array Std.U8 32#usize)) (i2 : Std.Usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (iter : core.ops.range.Range Std.Usize)
  (z8 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 64#usize))) × (alloc.vec.Vec Std.U8))
    ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z8, out))
  | some a4 =>
    let root ←
      run.KeyGen.pair_root
        {
          s,
          i,
          round := i1,
          kem := z,
          run := z1,
          signer := z2,
          held := v,
          seeds := z3,
          sent := v1,
          roots := z8,
          own := a,
          listed := v2,
          sid := a1,
          salt := a2,
          rho := a3,
          expected := z4,
          entries := z5,
          opening := z6,
          guard := z7
        } a4
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z8
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let v4 ← alloc.vec.Vec.push v3 a5
    let z9 := deref_mut_back v4
    let i3 ←
      run.KeyGen.other
        {
          s,
          i,
          round := i1,
          kem := z,
          run := z1,
          signer := z2,
          held := v,
          seeds := z3,
          sent := v1,
          roots := z9,
          own := a,
          listed := v2,
          sid := a1,
          salt := a2,
          rho := a3,
          expected := z4,
          entries := z5,
          opening := z6,
          guard := z7
        } a4
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
        got a4
    let x ←
      run.KeyGen.same_of
        {
          s,
          i,
          round := i1,
          kem := z,
          run := z1,
          signer := z2,
          held := v,
          seeds := z3,
          sent := v1,
          roots := z9,
          own := a,
          listed := v2,
          sid := a1,
          salt := a2,
          rho := a3,
          expected := z4,
          entries := z5,
          opening := z6,
          guard := z7
        } (Array.make 2#usize [ i2, i3 ]) a4 p
    let a6 ← mldsa.keccak.Xof.digest32 x
    let s1 ← lift (Array.to_slice a6)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, z9, out1))

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::compare]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.KeyGen.compare_loop
  (iter : core.ops.range.Range Std.Usize) (s : store.Setup) (i : Std.Usize)
  (i1 : Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z2 : zeroize.Zeroizing (Array (Array Std.U8 32#usize) 2#usize))
  (v : alloc.vec.Vec (Std.U32 × Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize))))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize) (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z7 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z8 : zeroize.Zeroizing (Array Std.U8 32#usize)) (i2 : Std.Usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z9, out1) => run.KeyGen.compare_loop.body s i i1 z z1 z2 v z3
      v1 a v2 a1 a2 a3 z5 z6 z7 z8 i2 got iter1 z9 out1)
    (iter, z4, out)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::compare]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.compare
  (self : run.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) × run.KeyGen)
  := do
  let r ← pingo.wire.Reader.new msg
  let n ← class.Class.n self.s.class
  let (r1, self1, r2) ← run.KeyGen.list self r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, self2, r4) ← run.KeyGen.unseal_all self1 r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r5 ← pingo.wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let z ←
          zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self2.kem
        let s := alloc.vec.Vec.deref self2.listed
        let a ← run.view self2.s s
        let i ← n - 1#usize
        let i1 ← 32#usize * i
        let i2 ← 64#usize + i1
        let out := alloc.vec.Vec.with_capacity Std.U8 i2
        let z1 ←
          run.KeyGen.draw 64#usize { self2 with kem := z, sid := a } 0#u8
            0#usize
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z1
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
        let i3 ← n - 1#usize
        let (z2, out2) ←
          run.KeyGen.compare_loop { start := 0#usize, «end» := i3 } self2.s
            self2.i self2.round z self2.run self2.signer self2.held self2.seeds
            self2.sent self2.roots self2.own self2.listed a self2.salt
            self2.rho self2.expected self2.entries self2.opening self2.guard
            self.i val out1
        ok (core.result.Result.Ok out2,
          { self2 with kem := z, roots := z2, sid := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r6, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r5, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r3, self1)

/-- [glaze_keygen::run::{glaze_keygen::run::KeyGen}::reply]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.KeyGen.reply
  {W : Type} (WorkersInst : Workers W) (self : run.KeyGen) (msg : Slice Std.U8)
  (workers : W) :
  Result (core.result.Result run.Next pingo.Abort)
  := do
  match self.round with
  | 1#uscalar =>
    let (r, self1) ← run.KeyGen.compare self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (run.Next.Send { self1 with round := i } val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        run.Next (core.convert.FromSame pingo.Abort) residual
  | 2#uscalar =>
    let (r, self1) ← run.KeyGen.commit WorkersInst self msg workers
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (run.Next.Send { self1 with round := i } val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        run.Next (core.convert.FromSame pingo.Abort) residual
  | 3#uscalar =>
    let (r, self1) ← run.KeyGen.open self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (run.Next.Send { self1 with round := i } val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        run.Next (core.convert.FromSame pingo.Abort) residual
  | _ => run.KeyGen.certify self msg

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::on]: loop body 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.Relay.on_loop0_loop0.body
  (all : alloc.vec.Vec Std.U32) (x : Std.Usize) (dealer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parcels)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all x
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← 32#usize * i3
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) parcels dealer
    let (i5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v j
    let i6 ← i5 + i4
    let v1 := index_mut_back1 i6
    let parcels1 := index_mut_back v1
    ok (cont (iter1, parcels1))

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::on]: loop 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.Relay.on_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (all : alloc.vec.Vec Std.U32) (x : Std.Usize) (dealer : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, parcels1) => run.Relay.on_loop0_loop0.body all x dealer iter1
      parcels1)
    (iter, parcels)

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::on]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.Relay.on_loop0.body
  (n : Std.Usize) (all : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parcels)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all x
    let dealer ← sets.dealer n i
    let parcels1 ←
      run.Relay.on_loop0_loop0 { start := 0#usize, «end» := n } parcels all x
        dealer
    ok (cont (iter1, parcels1))

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::on]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.Relay.on_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, parcels1) => run.Relay.on_loop0.body n all iter1 parcels1)
    (iter, parcels)

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::on]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.Relay.on (s : store.Setup) : Result run.Relay := do
  let n ← class.Class.n s.class
  let i ← pingo.ext.KEM + 32#usize
  let v ← alloc.vec.from_elem core.clone.CloneUsize i n
  let parcels ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize) v n
  let i1 ← class.Class.m s.class
  let all ← sets.subsets n i1
  let i2 := alloc.vec.Vec.len all
  let parcels1 ←
    run.Relay.on_loop0 { start := 0#usize, «end» := i2 } n parcels all
  let i3 ← store.Setup.opened s
  let i4 ← store.PACKED * i3
  let i5 ← i4 + 32#usize
  ok
    {
      s,
      seen := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
      common :=
        (Array.make 5#usize [
          64#usize, 64#usize, 64#usize, i5, pingo.ext.SIGNATURE
          ]),
      parcels := parcels1
    }

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::new]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.Relay.new
  (description : Slice Std.U8) :
  Result (core.result.Result run.Relay pingo.Abort)
  := do
  let r ← store.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← run.Relay.on val
    ok (core.result.Result.Ok r1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      run.Relay (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::width]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.Relay.width
  (self : run.Relay) (i : Std.Usize) (j : Std.Usize) : Result Std.Usize := do
  if j = i
  then ok 0#usize
  else
    let i1 := alloc.vec.Vec.len self.seen
    if i1 >= 3#usize
    then ok 0#usize
    else
      let b ← alloc.vec.Vec.is_empty Global self.seen
      if b
      then
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) self.parcels i
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          j
      else ok 32#usize

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::parts]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.Relay.parts_loop.body
  (self : run.Relay) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (Slice (alloc.vec.Vec Std.U8))) ((core.result.Result Unit pingo.Abort) ×
    pingo.wire.Reader × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, each))
  | some j =>
    let i1 ← run.Relay.width self i j
    let (r1, r2) ← pingo.wire.Reader.take r i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let part ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
      let (v, index_mut_back) ← Slice.index_mut_usize each j
      let s := alloc.vec.Vec.deref part
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      let s1 := index_mut_back v1
      ok (cont (iter1, r2, s1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, r2, each))

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::parts]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.Relay.parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Relay) (i : Std.Usize)
  (r : pingo.wire.Reader) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, r1, each1) => run.Relay.parts_loop.body self i iter1 r1 each1)
    (iter, r, each)

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::parts]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.Relay.parts
  (self : run.Relay) (i : Std.Usize) (r : pingo.wire.Reader)
  (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let i1 := Slice.len each
  run.Relay.parts_loop { start := 0#usize, «end» := i1 } self i r each

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::take]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.Relay.take
  (self : run.Relay) (i : Std.Usize) (message : Slice Std.U8)
  (common : alloc.vec.Vec Std.U8) (each : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice (alloc.vec.Vec Std.U8)))
  := do
  let r ← pingo.wire.Reader.new message
  let i1 := alloc.vec.Vec.len self.seen
  let i2 ← Array.index_usize self.common i1
  let (r1, r2) ← pingo.wire.Reader.take r i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common val
    let (r3, r4, each1) ← run.Relay.parts self i r2 each
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r5 ← pingo.wire.Reader.done r4
      ok (r5, common1, each1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r5, common1, each1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, common, each)

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::round]: loop body 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.Relay.round_loop0_loop0.body
  (common : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i := alloc.vec.Vec.len common
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) each j
    let i1 := alloc.vec.Vec.len v
    let i2 ← i + i1
    let reply := alloc.vec.Vec.with_capacity Std.U8 i2
    let s := alloc.vec.Vec.deref common
    let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) each j
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v1
    let s1 := alloc.vec.Vec.deref v2
    let reply2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply1 s1
    let out1 ← alloc.vec.Vec.push out reply2
    let each1 := index_mut_back v3
    ok (cont (iter1, each1, out1))

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::round]: loop 1:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.Relay.round_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (common : alloc.vec.Vec Std.U8)
  (each : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, each1, out1) => run.Relay.round_loop0_loop0.body common iter1
      each1 out1)
    (iter, each, out)

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::round]: loop body 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.run.Relay.round_loop0.body
  (s : store.Setup) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a : Array Std.Usize 5#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (common : alloc.vec.Vec Std.U8)
  (each : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((core.result.Result
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) pingo.Abort) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) n
    let out1 ←
      run.Relay.round_loop0_loop0 { start := 0#usize, «end» := n } common each
        out
    let v2 ← alloc.vec.Vec.push v common
    ok (done (core.result.Result.Ok out1, v2))
  | some i =>
    let v2 ← Slice.index_usize messages i
    let s1 := alloc.vec.Vec.deref v2
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut each)
    let (r, common1, s3) ←
      run.Relay.take { s, seen := v, common := a, parcels := v1 } i s1 common
        s2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let each1 := deref_mut_back s3
      ok (cont (iter1, common1, each1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
      ok (done (r1, v))

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::round]: loop 0:
    Source: 'glaze/keygen/src/run.rs' -/
@[rust_loop]
def _root_.glaze_keygen.run.Relay.round_loop0
  (iter : core.ops.range.Range Std.Usize) (s : store.Setup)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Array Std.Usize 5#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize)
  (common : alloc.vec.Vec Std.U8) (each : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, common1, each1) => run.Relay.round_loop0.body s v a v1
      messages n iter1 common1 each1)
    (iter, common, each)

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::round]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.Relay.round
  (self : run.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × run.Relay)
  := do
  let n := alloc.vec.Vec.len self.parcels
  let round := alloc.vec.Vec.len self.seen
  let i := Slice.len messages
  if i != n
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    if round >= 5#usize
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let each ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) n
      let (r, v) ←
        run.Relay.round_loop0 { start := 0#usize, «end» := n } self.s 
          self.seen self.common self.parcels messages n (alloc.vec.Vec.new
          Std.U8) each
      ok (r, { self with seen := v })

/-- [glaze_keygen::run::{glaze_keygen::run::Relay}::record]:
    Source: 'glaze/keygen/src/run.rs' -/
def _root_.glaze_keygen.run.Relay.record
  (self : run.Relay) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let i := alloc.vec.Vec.len self.seen
  if i < 4#usize
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 0#usize
    let s := alloc.vec.Vec.deref v
    let sid ← run.view self.s s
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let p ← run.toss sid s1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 2#usize
    let s2 := alloc.vec.Vec.deref v2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.seen 3#usize
    let s3 := alloc.vec.Vec.deref v3
    run.record self.s sid p s2 s3

end glaze_keygen
