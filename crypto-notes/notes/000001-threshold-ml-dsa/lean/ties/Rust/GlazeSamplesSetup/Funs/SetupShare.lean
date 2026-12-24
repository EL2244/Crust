-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesSetup.Types
import Rust.GlazeSamplesSetup.Funs.SetupShape
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::share::HAND]
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.share.HAND : Str := Rust.toStr "glaze-lasting/hand-cover"

/-- [glaze_lasting_samples::setup::share::POINT]
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.share.POINT : Str := Rust.toStr "glaze-lasting/point"

/-- [glaze_lasting_samples::setup::share::COVER]
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.share.COVER : Str := Rust.toStr "glaze-lasting/deal-cover"

/-- [glaze_lasting_samples::setup::share::BATCH]
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.share.BATCH : Std.Usize := 64#usize

/-- [glaze_lasting_samples::setup::share::key]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.key
  (draws : glaze_lasting.draws.Draws) (holder : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← setup.shape.WIDE * params.BASE
  glaze_lasting.draws.Draws.uniform_p draws (Rust.toStr "K") holder i

/-- [glaze_lasting_samples::setup::share::between]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.between
  (pairs : glaze_lasting.pairs.Pairs) (label : Str)
  (ends : Array Std.Usize 2#usize) (digest : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  let i ← Array.index_usize ends 0#usize
  let i1 ← lift (UScalar.cast_fromBool .Usize (i = pairs.place))
  let i2 ← Array.index_usize ends i1
  let s ← lift (Array.to_slice digest)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  glaze_lasting.pairs.Pairs.stream pairs i2 label ends s1

/-- [glaze_lasting_samples::setup::share::hand]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.hand
  (pairs : glaze_lasting.pairs.Pairs) (ends : Array Std.Usize 2#usize)
  (digest : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  setup.share.between pairs setup.share.HAND ends digest

/-- [glaze_lasting_samples::setup::share::point]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.point
  (pairs : glaze_lasting.pairs.Pairs) (ends : Array Std.Usize 2#usize)
  (digest : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  setup.share.between pairs setup.share.POINT ends digest

/-- [glaze_lasting_samples::setup::share::veil]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.veil
  (pairs : glaze_lasting.pairs.Pairs) (ends : Array Std.Usize 2#usize)
  (digest : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  setup.share.between pairs setup.share.COVER ends digest

/-- [glaze_lasting_samples::setup::share::pad]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.pad_loop0.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some j =>
    let b : Bool ←
      if j != h
      then
        do
        let b1 ←
          setup.shape.Shape.grows { form := f, threshold := i, parties := i1 }
            h j
        ok (¬ b1)
      else ok false
    let i2 ← lift (UScalar.cast_fromBool .Usize b)
    let held1 ← held + i2
    ok (cont (iter1, held1))

/-- [glaze_lasting_samples::setup::share::pad]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.pad_loop0
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (h : Std.Usize) (held : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, held1) => setup.share.pad_loop0.body f i i1 h iter1 held1)
    (iter, held)

/-- [glaze_lasting_samples::setup::share::pad]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.pad_loop1_loop0.body
  (pad : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) (next : Std.Usize)
  (k : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (shares : Slice moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some x =>
    let i ← «at» + params.BASE
    let i1 ← i + x
    let f ← Slice.index_usize shares i1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) pad
    let i2 ← next + x
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) k
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 x
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f3
    let i3 ← «at» + params.BASE
    let i4 ← i3 + x
    let s ← Slice.update shares i4 f4
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::setup::share::pad]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.pad_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (shares : Slice moulin_core.field.Fp)
  (pad : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) (next : Std.Usize)
  (k : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, shares1) => setup.share.pad_loop1_loop0.body pad «at» next k
      iter1 shares1)
    (iter, shares)

/-- [glaze_lasting_samples::setup::share::pad]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.pad_loop1.body
  (pairs : glaze_lasting.pairs.Pairs) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (draws : glaze_lasting.draws.Draws) (h : Std.Usize)
  (size : Std.Usize)
  (pad : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (shares : Slice moulin_core.field.Fp)
  («at» : Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × Std.Usize × Std.Usize) (Slice
    moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some j =>
    if j != h
    then
      let b ←
        setup.shape.Shape.grows { form := f, threshold := i, parties := i1 } h
          j
      if b
      then
        if j != h
        then
          let i2 ←
            setup.shape.Shape.handed_for
              { form := f, threshold := i, parties := i1 } h j
          let at1 ← «at» + i2
          ok (cont (iter1, shares, at1, next))
        else ok (cont (iter1, shares, «at», next))
      else
        let k ←
          if j = pairs.place
          then setup.share.key draws h
          else
            do
            let v ←
              alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
                moulin_core.field.Fp.ZERO size
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
        let shares1 ←
          setup.share.pad_loop1_loop0 { start := 0#usize, «end» := size }
            shares pad «at» next k
        let next1 ← next + size
        if j != h
        then
          let i2 ←
            setup.shape.Shape.handed_for
              { form := f, threshold := i, parties := i1 } h j
          let at1 ← «at» + i2
          ok (cont (iter1, shares1, at1, next1))
        else ok (cont (iter1, shares1, «at», next1))
    else
      if j != h
      then
        let i2 ←
          setup.shape.Shape.handed_for
            { form := f, threshold := i, parties := i1 } h j
        let at1 ← «at» + i2
        ok (cont (iter1, shares, at1, next))
      else ok (cont (iter1, shares, «at», next))

/-- [glaze_lasting_samples::setup::share::pad]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.pad_loop1
  (pairs : glaze_lasting.pairs.Pairs) (iter : core.ops.range.Range Std.Usize)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (draws : glaze_lasting.draws.Draws) (h : Std.Usize)
  (shares : Slice moulin_core.field.Fp) (size : Std.Usize)
  (pad : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) (next : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, shares1, at1, next1) => setup.share.pad_loop1.body pairs f i
      i1 draws h size pad iter1 shares1 at1 next1)
    (iter, shares, «at», next)

/-- [glaze_lasting_samples::setup::share::pad]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.pad
  (shape : setup.shape.Shape) (pairs : glaze_lasting.pairs.Pairs)
  (draws : glaze_lasting.draws.Draws) (digest : Array Std.U8 64#usize)
  (h : Std.Usize) (shares : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let size ← setup.shape.WIDE * params.BASE
  let held ←
    setup.share.pad_loop0 { start := 0#usize, «end» := shape.parties }
      shape.form shape.threshold shape.parties h 0#usize
  let i ← held * size
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let pad ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let s ← lift (Array.to_slice digest)
  let i1 ← lift (UScalar.cast .U8 h)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) pad
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s4 ←
    glaze_lasting.pairs.Pairs.add_zero_p pairs (Rust.toStr "glaze-lasting/hand-pad")
      s2 s3
  let v2 := deref_mut_back1 s4
  let pad1 := deref_mut_back v2
  setup.share.pad_loop1 pairs { start := 0#usize, «end» := shape.parties }
    shape.form shape.threshold shape.parties draws h shares size pad1 0#usize
    0#usize

/-- [glaze_lasting_samples::setup::share::cover]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.cover_loop.body
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × mldsa.keccak.Stream) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let f ← Slice.index_usize values x
    let (f1, s1) ← glaze_lasting.pairs.draw_p s
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let s2 ← Slice.update values x f2
    ok (cont (iter1, s2, s1))

/-- [glaze_lasting_samples::setup::share::cover]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.cover_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (s : mldsa.keccak.Stream) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1, s1) => setup.share.cover_loop.body iter1 values1 s1)
    (iter, values, s)

/-- [glaze_lasting_samples::setup::share::cover]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.cover
  (values : Slice moulin_core.field.Fp) (s : mldsa.keccak.Stream) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len values
  setup.share.cover_loop { start := 0#usize, «end» := i } values s

/-- [glaze_lasting_samples::setup::share::uncover]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.uncover_loop.body
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × mldsa.keccak.Stream) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let f ← Slice.index_usize values x
    let (f1, s1) ← glaze_lasting.pairs.draw_p s
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let s2 ← Slice.update values x f2
    ok (cont (iter1, s2, s1))

/-- [glaze_lasting_samples::setup::share::uncover]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.uncover_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (s : mldsa.keccak.Stream) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1, s1) => setup.share.uncover_loop.body iter1 values1
      s1)
    (iter, values, s)

/-- [glaze_lasting_samples::setup::share::uncover]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.uncover
  (values : Slice moulin_core.field.Fp) (s : mldsa.keccak.Stream) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len values
  setup.share.uncover_loop { start := 0#usize, «end» := i } values s

/-- [glaze_lasting_samples::setup::share::hand_over]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.hand_over_loop0.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (draws : glaze_lasting.draws.Draws) (digest : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (handed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done handed)
  | some h =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
        handed h
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s2 ←
      setup.share.pad { form := f, threshold := i, parties := i1 }
        { set := v, place := own, keys := z } draws digest h s1
    let v2 := deref_mut_back1 s2
    let s3 := deref_mut_back v2
    let handed1 := index_mut_back s3
    ok (cont (iter1, handed1))

/-- [glaze_lasting_samples::setup::share::hand_over]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.hand_over_loop0
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (draws : glaze_lasting.draws.Draws) (digest : Array Std.U8 64#usize)
  (handed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, handed1) => setup.share.hand_over_loop0.body f i i1 v own z
      draws digest iter1 handed1)
    (iter, handed)

/-- [glaze_lasting_samples::setup::share::hand_over]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.hand_over_loop1.body
  (pairs : glaze_lasting.pairs.Pairs) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (digest : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (handed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) (out : alloc.vec.Vec Std.U8)
  (rest : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))) ×
    (alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) ((alloc.vec.Vec Std.U8) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, rest))
  | some h =>
    if h != pairs.place
    then
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
          handed h
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s2 ←
        setup.share.hand { set := v, place := i, keys := z }
          (Array.make 2#usize [ pairs.place, h ]) digest
      let s3 ← setup.share.cover s1 s2
      let v2 := deref_mut_back1 s3
      let s4 := deref_mut_back v2
      let handed1 := index_mut_back s4
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
          handed1 h
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s5
      let s6 := alloc.vec.Vec.deref v3
      let v4 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s6
      let s7 := alloc.vec.Vec.deref v4
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
      let (v5, deref_mut_back2) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) rest
      let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
      let s9 ←
        setup.share.hand { set := v, place := i, keys := z }
          (Array.make 2#usize [ h, pairs.place ]) digest
      let s10 ← setup.share.uncover s8 s9
      let v6 := deref_mut_back3 s10
      let rest1 := deref_mut_back2 v6
      ok (cont (iter1, handed1, out1, rest1))
    else ok (cont (iter1, handed, out, rest))

/-- [glaze_lasting_samples::setup::share::hand_over]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.hand_over_loop1
  (pairs : glaze_lasting.pairs.Pairs) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (digest : Array Std.U8 64#usize)
  (handed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) (out : alloc.vec.Vec Std.U8)
  (rest : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, handed1, out1, rest1) => setup.share.hand_over_loop1.body
      pairs v i z digest iter1 handed1 out1 rest1)
    (iter, handed, out, rest)

/-- [glaze_lasting_samples::setup::share::hand_over]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.hand_over
  (shape : setup.shape.Shape) (pairs : glaze_lasting.pairs.Pairs)
  (draws : glaze_lasting.draws.Draws) (digest : Array Std.U8 64#usize)
  (handed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let handed1 ←
    setup.share.hand_over_loop0 { start := 0#usize, «end» := shape.parties }
      shape.form shape.threshold shape.parties pairs.set pairs.place 
      pairs.keys draws digest handed
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))) handed1
      pairs.place
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s1
  let rest ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  setup.share.hand_over_loop1 pairs
    { start := 0#usize, «end» := shape.parties } pairs.set pairs.place
    pairs.keys digest handed1 (alloc.vec.Vec.new Std.U8) rest

/-- [glaze_lasting_samples::setup::share::of_pair]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.of_pair_loop.body
  (shape : setup.shape.Shape) (own : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some l =>
    if l != own
    then
      let i ← setup.shape.Shape.handed_for shape own l
      let at1 ← «at» + i
      ok (cont (iter1, at1))
    else ok (cont (iter1, «at»))

/-- [glaze_lasting_samples::setup::share::of_pair]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.of_pair_loop
  (iter : core.ops.range.Range Std.Usize) (shape : setup.shape.Shape)
  (own : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => setup.share.of_pair_loop.body shape own iter1 at1)
    (iter, «at»)

/-- [glaze_lasting_samples::setup::share::of_pair]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.of_pair
  (shape : setup.shape.Shape) (draws : glaze_lasting.draws.Draws)
  (own : Std.Usize) (j : Std.Usize) (values : Slice moulin_core.field.Fp) :
  Result glaze_lasting.setup.transfers.Handed
  := do
  let «at» ←
    setup.share.of_pair_loop { start := 0#usize, «end» := j } shape own 0#usize
  let i ← setup.shape.Shape.handed_for shape own j
  let «end» ← «at» + i
  let b ← setup.shape.Shape.grows shape own j
  if b
  then
    let s ← setup.share.key draws j
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) values { start := «at», «end» }
    let v ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s1
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    ok { wide := s, other := s2 }
  else
    let i1 ← «at» + params.BASE
    let a ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) values { start := «at», «end» := i1 }
    let i2 ← «at» + params.BASE
    let z ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) values { start := i2, «end» }
    let v ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone z
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let v1 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone a
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    ok { wide := s, other := s1 }

/-- [glaze_lasting_samples::setup::share::raise]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.raise_loop.body
  (dealt : alloc.vec.Vec Std.U32)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (v : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) dealt
        x
    let i1 ← lift (UScalar.cast .Usize i)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) w
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v2 x
    let f1 ← glaze_lasting.draws.mod_p i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) dealt
        x
    let i4 ← lift (UScalar.cast .Usize i3)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 i4
    let v4 := index_mut_back f2
    let v5 := deref_mut_back v4
    ok (cont (iter1, v5))

/-- [glaze_lasting_samples::setup::share::raise]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.raise_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (dealt : alloc.vec.Vec Std.U32)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, v1) => setup.share.raise_loop.body dealt w iter1 v1)
    (iter, v)

/-- [glaze_lasting_samples::setup::share::raise]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.raise
  (shape : setup.shape.Shape) (pairs : glaze_lasting.pairs.Pairs)
  (draws : glaze_lasting.draws.Draws) (digest : Array Std.U8 64#usize)
  (v : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)))
  := do
  let dealt ← setup.shape.Shape.dealt_by shape pairs.place
  let i := alloc.vec.Vec.len dealt
  let w ←
    glaze_lasting.draws.Draws.chain draws (Rust.toStr "w") 0#usize params.LIFT i
  let i1 := alloc.vec.Vec.len dealt
  let v1 ← setup.share.raise_loop { start := 0#usize, «end» := i1 } v dealt w
  let s ← lift (Array.to_slice digest)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 ←
    glaze_lasting.pairs.Pairs.add_zero_p pairs (Rust.toStr "glaze-lasting/lift-pad")
      s1 s2
  let v3 := deref_mut_back1 s3
  let v4 := deref_mut_back v3
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
  let s4 := alloc.vec.Vec.deref v5
  let v6 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s4
  ok (v6, w)

/-- [glaze_lasting_samples::setup::share::weight]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.weight_loop.body
  (points : Slice Std.I64) (k : Std.Usize) (x : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (above : glaze_lasting.zq.Zq)
  (below : glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Zq ×
    glaze_lasting.zq.Zq) (glaze_lasting.zq.Zq × glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some l =>
    if l != k
    then
      let i ← Slice.index_usize points l
      let i1 ← x - i
      let z ← glaze_lasting.zq.Zq.from_i64 i1
      let above1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul above z
      let i2 ← Slice.index_usize points k
      let i3 ← Slice.index_usize points l
      let i4 ← i2 - i3
      let z1 ← glaze_lasting.zq.Zq.from_i64 i4
      let below1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul below z1
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [glaze_lasting_samples::setup::share::weight]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.weight_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.I64)
  (k : Std.Usize) (x : Std.I64) (above : glaze_lasting.zq.Zq)
  (below : glaze_lasting.zq.Zq) :
  Result (glaze_lasting.zq.Zq × glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, above1, below1) => setup.share.weight_loop.body points k x
      iter1 above1 below1)
    (iter, above, below)

/-- [glaze_lasting_samples::setup::share::weight]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.weight
  (points : Slice Std.I64) (k : Std.Usize) (x : Std.I64) :
  Result glaze_lasting.zq.Zq
  := do
  let i := Slice.len points
  let (above, below) ←
    setup.share.weight_loop { start := 0#usize, «end» := i } points k x
      glaze_lasting.zq.Zq.ONE glaze_lasting.zq.Zq.ONE
  let z ← glaze_lasting.zq.Zq.inverse below
  glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul above z

/-- [glaze_lasting_samples::setup::share::through]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.through_loop.body
  (known : Slice glaze_lasting.zq.Zq) (x : Std.Usize)
  (weights : Slice glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (sum : glaze_lasting.zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Sum)
    glaze_lasting.zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← k * setup.share.BATCH
    let i1 ← i + x
    let z ← Slice.index_usize known i1
    let z1 ← Slice.index_usize weights k
    let sum1 ← glaze_lasting.zq.Sum.add_product sum z z1
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::setup::share::through]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.through_loop
  (iter : core.ops.range.Range Std.Usize) (known : Slice glaze_lasting.zq.Zq)
  (x : Std.Usize) (weights : Slice glaze_lasting.zq.Zq)
  (sum : glaze_lasting.zq.Sum) :
  Result glaze_lasting.zq.Sum
  := do
  loop
    (fun (iter1, sum1) => setup.share.through_loop.body known x weights iter1
      sum1)
    (iter, sum)

/-- [glaze_lasting_samples::setup::share::through]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.through
  (known : Slice glaze_lasting.zq.Zq) (x : Std.Usize)
  (weights : Slice glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  let i := Slice.len weights
  let sum ←
    setup.share.through_loop { start := 0#usize, «end» := i } known x weights
      glaze_lasting.zq.Sum.ZERO
  glaze_lasting.zq.Sum.reduce sum

/-- [glaze_lasting_samples::setup::share::spread]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop0.body
  (pairs : glaze_lasting.pairs.Pairs) (f : params.Form) (t : Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (digest : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec Std.I64)
  (streams : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × (alloc.vec.Vec mldsa.keccak.Stream)) ((alloc.vec.Vec Std.I64) ×
    (alloc.vec.Vec mldsa.keccak.Stream)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, streams))
  | some j =>
    if j != pairs.place
    then
      let b ←
        setup.shape.Shape.near { form := f, threshold := t, parties := i }
          pairs.place j
      if b
      then
        let i1 ← lift (UScalar.hcast .I64 j)
        let i2 ← i1 + 1#i64
        let points1 ← alloc.vec.Vec.push points i2
        let s ←
          setup.share.point { set := v, place := own, keys := z }
            (Array.make 2#usize [ pairs.place, j ]) digest
        let streams1 ← alloc.vec.Vec.push streams s
        ok (cont (iter1, points1, streams1))
      else ok (cont (iter1, points, streams))
    else ok (cont (iter1, points, streams))

/-- [glaze_lasting_samples::setup::share::spread]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop0
  (pairs : glaze_lasting.pairs.Pairs) (iter : core.ops.range.Range Std.Usize)
  (f : params.Form) (t : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (digest : Array Std.U8 64#usize) (points : alloc.vec.Vec Std.I64)
  (streams : alloc.vec.Vec mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.I64) × (alloc.vec.Vec mldsa.keccak.Stream))
  := do
  loop
    (fun (iter1, points1, streams1) => setup.share.spread_loop0.body pairs f t
      i v own z digest iter1 points1 streams1)
    (iter, points, streams)

/-- [glaze_lasting_samples::setup::share::spread]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop1_loop0.body
  (points : alloc.vec.Vec Std.I64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let s := alloc.vec.Vec.deref points
    let i ← lift (UScalar.hcast .I64 j)
    let i1 ← i + 1#i64
    let z ← setup.share.weight s k i1
    let weights1 ← alloc.vec.Vec.push weights z
    ok (cont (iter1, weights1))

/-- [glaze_lasting_samples::setup::share::spread]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.I64)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) (j : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, weights1) => setup.share.spread_loop1_loop0.body points j
      iter1 weights1)
    (iter, weights)

/-- [glaze_lasting_samples::setup::share::spread]: loop body 3:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop1_loop1.body
  (points : alloc.vec.Vec Std.I64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let s := alloc.vec.Vec.deref points
    let i ← lift (UScalar.hcast .I64 j)
    let i1 ← i + 1#i64
    let z ← setup.share.weight s k i1
    let weights1 ← alloc.vec.Vec.push weights z
    ok (cont (iter1, weights1))

/-- [glaze_lasting_samples::setup::share::spread]: loop 3:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.I64)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) (j : Std.Usize) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, weights1) => setup.share.spread_loop1_loop1.body points j
      iter1 weights1)
    (iter, weights)

/-- [glaze_lasting_samples::setup::share::spread]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop1.body
  (shape : setup.shape.Shape) (pairs : glaze_lasting.pairs.Pairs)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (w : Slice moulin_mpc.ring.int192.I192) (points : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq) × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)))) ((alloc.vec.Vec glaze_lasting.zq.Zq)
    × (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, out))
  | some j =>
    if j = pairs.place
    then
      let weights1 ←
        setup.share.spread_loop1_loop0
          { start := 0#usize, «end» := shape.threshold } points weights j
      let i2 := Slice.len w
      let v ←
        alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
          glaze_lasting.zq.Zq.ZERO i2
      let s ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
      let out1 ← alloc.vec.Vec.push out s
      ok (cont (iter1, weights1, out1))
    else
      let b ←
        setup.shape.Shape.near { form := f, threshold := i, parties := i1 }
          pairs.place j
      if b
      then ok (cont (iter1, weights, out))
      else
        let weights1 ←
          setup.share.spread_loop1_loop1
            { start := 0#usize, «end» := shape.threshold } points weights j
        let i2 := Slice.len w
        let v ←
          alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
            glaze_lasting.zq.Zq.ZERO i2
        let s ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
        let out1 ← alloc.vec.Vec.push out s
        ok (cont (iter1, weights1, out1))

/-- [glaze_lasting_samples::setup::share::spread]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop1
  (shape : setup.shape.Shape) (pairs : glaze_lasting.pairs.Pairs)
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (w : Slice moulin_mpc.ring.int192.I192)
  (points : alloc.vec.Vec Std.I64)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) :
  Result ((alloc.vec.Vec glaze_lasting.zq.Zq) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  loop
    (fun (iter1, weights1, out1) => setup.share.spread_loop1.body shape pairs f
      i i1 w points iter1 weights1 out1)
    (iter, weights, out)

/-- [glaze_lasting_samples::setup::share::spread]: loop body 5:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop2_loop0.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec mldsa.keccak.Stream)
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Stream) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) ((alloc.vec.Vec mldsa.keccak.Stream) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, known))
  | some k =>
    let i ← k - 1#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Stream) streams i
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) known
    let i1 ← k * setup.share.BATCH
    let i2 ← k * setup.share.BATCH
    let i3 ← i2 + count
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_lasting.zq.Zq) v { start := i1, «end» := i3 }
    let (s2, s3) ← glaze_lasting.zq.Zq.fill s s1
    let v1 := index_mut_back1 s3
    let known1 := deref_mut_back v1
    let streams1 := index_mut_back s2
    ok (cont (iter1, streams1, known1))

/-- [glaze_lasting_samples::setup::share::spread]: loop 5:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec mldsa.keccak.Stream)
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (count : Std.Usize) :
  Result ((alloc.vec.Vec mldsa.keccak.Stream) × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, streams1, known1) => setup.share.spread_loop2_loop0.body count
      iter1 streams1 known1)
    (iter, streams, known)

/-- [glaze_lasting_samples::setup::share::spread]: loop body 7:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop2_loop1_loop0.body
  (shape : setup.shape.Shape) (weights : alloc.vec.Vec glaze_lasting.zq.Zq)
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (first : Std.Usize) (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))))
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) known
    let s := alloc.vec.Vec.deref v
    let i ← shape.threshold * r
    let i1 ← r + 1#usize
    let i2 ← shape.threshold * i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_lasting.zq.Zq) weights { start := i, «end» := i2 }
    let z ← setup.share.through s x s1
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) out r
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s2
    let i3 ← first * setup.share.BATCH
    let i4 ← i3 + x
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v1 i4
    let v2 := index_mut_back1 z
    let s3 := deref_mut_back v2
    let out1 := index_mut_back s3
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::share::spread]: loop 7:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop2_loop1_loop0
  (shape : setup.shape.Shape) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq)))
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (first : Std.Usize) (x : Std.Usize) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, out1) => setup.share.spread_loop2_loop1_loop0.body shape
      weights known first x iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::share::spread]: loop body 6:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop2_loop1.body
  (shape : setup.shape.Shape) (w : Slice moulin_mpc.ring.int192.I192)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq)))
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    ((alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, known))
  | some x =>
    let i ← first * setup.share.BATCH
    let i1 ← i + x
    let i2 ← Slice.index_usize w i1
    let z ← glaze_lasting.zq.Zq.from_big i2
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithNegZq.neg z
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) known
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) v x
    let i3 := alloc.vec.Vec.len out
    let v1 := index_mut_back z1
    let known1 := deref_mut_back v1
    let out1 ←
      setup.share.spread_loop2_loop1_loop0 shape
        { start := 0#usize, «end» := i3 } weights out known1 first x
    ok (cont (iter1, out1, known1))

/-- [glaze_lasting_samples::setup::share::spread]: loop 6:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop2_loop1
  (shape : setup.shape.Shape) (iter : core.ops.range.Range Std.Usize)
  (w : Slice moulin_mpc.ring.int192.I192)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq)))
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (first : Std.Usize) :
  Result ((alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, out1, known1) => setup.share.spread_loop2_loop1.body shape w
      weights first iter1 out1 known1)
    (iter, out, known)

/-- [glaze_lasting_samples::setup::share::spread]: loop body 4:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.spread_loop2.body
  (shape : setup.shape.Shape) (w : Slice moulin_mpc.ring.int192.I192)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec mldsa.keccak.Stream)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq)))
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Stream) × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq))) × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq))) (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let i := Slice.len w
    let i1 ← first * setup.share.BATCH
    let i2 ← i - i1
    let count ←
      if i2 < setup.share.BATCH
      then do
           let i3 := Slice.len w
           let i4 ← first * setup.share.BATCH
           i3 - i4
      else ok setup.share.BATCH
    let (streams1, known1) ←
      setup.share.spread_loop2_loop0
        { start := 1#usize, «end» := shape.threshold } streams known count
    let (out1, known2) ←
      setup.share.spread_loop2_loop1 shape { start := 0#usize, «end» := count }
        w weights out known1 first
    ok (cont (iter1, streams1, out1, known2))

/-- [glaze_lasting_samples::setup::share::spread]: loop 4:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.spread_loop2
  (shape : setup.shape.Shape) (iter : core.ops.range.Range Std.Usize)
  (w : Slice moulin_mpc.ring.int192.I192)
  (streams : alloc.vec.Vec mldsa.keccak.Stream)
  (weights : alloc.vec.Vec glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq)))
  (known : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, streams1, out1, known1) => setup.share.spread_loop2.body shape
      w weights iter1 streams1 out1 known1)
    (iter, streams, out, known)

/-- [glaze_lasting_samples::setup::share::spread]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.spread
  (shape : setup.shape.Shape) (pairs : glaze_lasting.pairs.Pairs)
  (digest : Array Std.U8 64#usize) (w : Slice moulin_mpc.ring.int192.I192) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#i64 ] : Array Std.I64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let streams :=
    alloc.vec.Vec.with_capacity mldsa.keccak.Stream shape.threshold
  let (points, streams1) ←
    setup.share.spread_loop0 pairs { start := 0#usize, «end» := shape.parties }
      shape.form shape.threshold shape.parties pairs.set pairs.place 
      pairs.keys digest ret streams
  let (weights, out) ←
    setup.share.spread_loop1 shape pairs
      { start := 0#usize, «end» := shape.parties } shape.form shape.threshold
      shape.parties w points (alloc.vec.Vec.new glaze_lasting.zq.Zq)
      (alloc.vec.Vec.new (moulin_core.secret.Secret (alloc.vec.Vec
      glaze_lasting.zq.Zq)))
  let i ← shape.threshold * setup.share.BATCH
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO i
  let known ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len w
  let i2 ← core.num.Usize.div_ceil i1 setup.share.BATCH
  setup.share.spread_loop2 shape { start := 0#usize, «end» := i2 } w streams1
    weights out known

/-- [glaze_lasting_samples::setup::share::drawn]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.drawn
  (s : mldsa.keccak.Stream) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let v ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s2) ← glaze_lasting.zq.Zq.fill s s1
  let v2 := deref_mut_back1 s2
  ok (deref_mut_back v2)

/-- [glaze_lasting_samples::setup::share::add_at]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.add_at_loop.body
  («at» : Slice Std.U32) (values : Slice glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq)) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let i ← Slice.index_usize «at» x
    let i1 ← lift (UScalar.cast .Usize i)
    let (z, index_mut_back) ← Slice.index_mut_usize sums i1
    let z1 ← Slice.index_usize values x
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z1
    let s := index_mut_back z2
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::setup::share::add_at]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.add_at_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_lasting.zq.Zq)
  («at» : Slice Std.U32) (values : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, sums1) => setup.share.add_at_loop.body «at» values iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting_samples::setup::share::add_at]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.add_at
  (sums : Slice glaze_lasting.zq.Zq) («at» : Slice Std.U32)
  (values : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  let i := Slice.len values
  setup.share.add_at_loop { start := 0#usize, «end» := i } sums «at» values

/-- [glaze_lasting_samples::setup::share::take_at]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.take_at_loop.body
  («at» : Slice Std.U32) (values : Slice glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq)) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let i ← Slice.index_usize «at» x
    let i1 ← lift (UScalar.cast .Usize i)
    let (z, index_mut_back) ← Slice.index_mut_usize sums i1
    let z1 ← Slice.index_usize values x
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign z z1
    let s := index_mut_back z2
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::setup::share::take_at]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.take_at_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_lasting.zq.Zq)
  («at» : Slice Std.U32) (values : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, sums1) => setup.share.take_at_loop.body «at» values iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting_samples::setup::share::take_at]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.take_at
  (sums : Slice glaze_lasting.zq.Zq) («at» : Slice Std.U32)
  (values : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  let i := Slice.len values
  setup.share.take_at_loop { start := 0#usize, «end» := i } sums «at» values

/-- [glaze_lasting_samples::setup::share::add_all]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.add_all_loop.body
  (values : Slice glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_lasting.zq.Zq)) (Slice glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let (z, index_mut_back) ← Slice.index_mut_usize sums x
    let z1 ← Slice.index_usize values x
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z1
    let s := index_mut_back z2
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::setup::share::add_all]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.add_all_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice glaze_lasting.zq.Zq)
  (values : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, sums1) => setup.share.add_all_loop.body values iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_samples::setup::share::add_all]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.add_all
  (sums : Slice glaze_lasting.zq.Zq) (values : Slice glaze_lasting.zq.Zq) :
  Result (Slice glaze_lasting.zq.Zq)
  := do
  let i := Slice.len values
  setup.share.add_all_loop { start := 0#usize, «end» := i } sums values

/-- [glaze_lasting_samples::setup::share::deal]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.deal_loop0.body
  (o : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (share : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done share)
  | some x =>
    let f ← Slice.index_usize o x
    let i ← moulin_core.field.Fp.centred f
    let z ← glaze_lasting.zq.Zq.from_i64 i
    let share1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes share z
    ok (cont (iter1, share1))

/-- [glaze_lasting_samples::setup::share::deal]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (o : Slice moulin_core.field.Fp)
  (share : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, share1) => setup.share.deal_loop0.body o iter1 share1)
    (iter, share)

/-- [glaze_lasting_samples::setup::share::deal]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.share.deal_loop1.body
  (pairs : glaze_lasting.pairs.Pairs) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (i2 : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (digest : Array Std.U8 64#usize) (w : Slice moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (out : alloc.vec.Vec Std.U8) (r : Std.Usize)
  (share : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) ×
    (alloc.vec.Vec Std.U8) × Std.Usize × (moulin_core.secret.Secret
    (alloc.vec.Vec glaze_lasting.zq.Zq))) ((alloc.vec.Vec Std.U8) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, share))
  | some j =>
    let dealt ←
      setup.shape.Shape.dealt_by { form := f, threshold := i, parties := i1 } j
    let (share1, iter2) ←
      if j = pairs.place
      then
        do
        let (v1, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) share
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let s1 := alloc.vec.Vec.deref dealt
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
            values r
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s2
        let s3 := alloc.vec.Vec.deref v2
        let s4 ← setup.share.add_at s s1 s3
        let v3 := deref_mut_back1 s4
        let share2 := deref_mut_back v3
        ok (share2, iter1)
      else
        do
        let b ←
          setup.shape.Shape.near { form := f, threshold := i, parties := i1 } j
            pairs.place
        let s ←
          if b
          then
            do
            let (v1, deref_mut_back) ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) share
            let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
            let s2 := alloc.vec.Vec.deref dealt
            let s3 ←
              setup.share.point { set := v, place := i2, keys := z }
                (Array.make 2#usize [ j, pairs.place ]) digest
            let i3 := alloc.vec.Vec.len dealt
            let s4 ← setup.share.drawn s3 i3
            let v2 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s4
            let s5 := alloc.vec.Vec.deref v2
            let s6 ← setup.share.add_at s1 s2 s5
            let v3 := deref_mut_back1 s6
            ok (deref_mut_back v3)
          else
            do
            let (v1, deref_mut_back) ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) share
            let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
            let s2 := alloc.vec.Vec.deref dealt
            let s3 ←
              setup.share.veil { set := v, place := i2, keys := z }
                (Array.make 2#usize [ j, pairs.place ]) digest
            let i3 := alloc.vec.Vec.len dealt
            let s4 ← setup.share.drawn s3 i3
            let v2 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s4
            let s5 := alloc.vec.Vec.deref v2
            let s6 ← setup.share.take_at s1 s2 s5
            let v3 := deref_mut_back1 s6
            ok (deref_mut_back v3)
        ok (s, iter1)
    let (values1, out1) ←
      if j != pairs.place
      then
        do
        let b ←
          setup.shape.Shape.near { form := f, threshold := i, parties := i1 }
            pairs.place j
        if b
        then ok (values, out)
        else
          let (s, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
              values r
          let (v1, deref_mut_back) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
          let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
          let s2 ←
            setup.share.veil { set := v, place := i2, keys := z }
              (Array.make 2#usize [ pairs.place, j ]) digest
          let i3 := Slice.len w
          let s3 ← setup.share.drawn s2 i3
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s3
          let s4 := alloc.vec.Vec.deref v2
          let s5 ← setup.share.add_all s1 s4
          let v3 := deref_mut_back1 s5
          let s6 := deref_mut_back v3
          let values2 := index_mut_back s6
          let s7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
              values2 r
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s7
          let s8 := alloc.vec.Vec.deref v4
          let out2 ← glaze_lasting.zq.pack s8 out
          ok (values2, out2)
      else ok (values, out)
    let b : Bool ←
      if j = pairs.place
      then ok true
      else
        do
        let b1 ←
          setup.shape.Shape.near { form := f, threshold := i, parties := i1 }
            pairs.place j
        ok (¬ b1)
    let i3 ← lift (UScalar.cast_fromBool .Usize b)
    let r1 ← r + i3
    ok (cont (iter2, values1, out1, r1, share1))

/-- [glaze_lasting_samples::setup::share::deal]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.share.deal_loop1
  (pairs : glaze_lasting.pairs.Pairs) (iter : core.ops.range.Range Std.Usize)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (i2 : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (digest : Array Std.U8 64#usize) (w : Slice moulin_mpc.ring.int192.I192)
  (values : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  glaze_lasting.zq.Zq))) (out : alloc.vec.Vec Std.U8) (r : Std.Usize)
  (share : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, values1, out1, r1, share1) => setup.share.deal_loop1.body
      pairs f i i1 v i2 z digest w iter1 values1 out1 r1 share1)
    (iter, values, out, r, share)

/-- [glaze_lasting_samples::setup::share::deal]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.deal
  (shape : setup.shape.Shape) (pairs : glaze_lasting.pairs.Pairs)
  (digest : Array Std.U8 64#usize) (o : Slice moulin_core.field.Fp)
  (w : Slice moulin_mpc.ring.int192.I192) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  let values ← setup.share.spread shape pairs digest w
  let i := Slice.len o
  let v := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq i
  let share ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len o
  let share1 ← setup.share.deal_loop0 { start := 0#usize, «end» := i1 } o share
  setup.share.deal_loop1 pairs { start := 0#usize, «end» := shape.parties }
    shape.form shape.threshold shape.parties pairs.set pairs.place pairs.keys
    digest w values (alloc.vec.Vec.new Std.U8) 0#usize share1

/-- [glaze_lasting_samples::setup::share::dealt]:
    Source: 'glaze/lasting-samples/src/setup/share.rs' -/
def _root_.glaze_lasting_samples.setup.share.dealt
  (shape : setup.shape.Shape) (share : Slice glaze_lasting.zq.Zq)
  (sums : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) × (Slice
    glaze_lasting.zq.Zq))
  := do
  let i ← setup.shape.Shape.sums shape
  let o ← glaze_lasting.zq.unpack sums i
  let r ← core.option.Option.ok_or o glaze_lasting.error.Abort.Form
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let share1 ← setup.share.add_all share s
    ok (core.result.Result.Ok (), share1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, share)

end glaze_lasting_samples
