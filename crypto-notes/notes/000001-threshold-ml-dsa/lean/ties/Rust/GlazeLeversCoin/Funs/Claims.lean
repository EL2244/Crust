-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversCoin.Types
import Rust.GlazeLeversCoin.Funs.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::claims::words]: loop body 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.words_loop0.body
  (layout1 : layout.Layout) (s : mldsa.keccak.Stream)
  (psi : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec
    moulin_core.field.Fp)) (mldsa.keccak.Stream × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let i := alloc.vec.Vec.len psi
  let i1 ← layout.Layout.impl.masks layout1
  let i2 ← i1 + 1#usize
  if i < i2
  then
    let (f, s1) ← glaze_lasting.pairs.draw_p s
    let psi1 ← alloc.vec.Vec.push psi f
    ok (cont (s1, psi1))
  else ok (done (s, psi))

/-- [glaze_lasting_levers::claims::words]: loop 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.words_loop0
  (layout1 : layout.Layout) (s : mldsa.keccak.Stream)
  (psi : alloc.vec.Vec moulin_core.field.Fp) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (s1, psi1) => claims.words_loop0.body layout1 s1 psi1)
    (s, psi)

/-- [glaze_lasting_levers::claims::words]: loop body 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.words_loop1.body
  (layout1 : layout.Layout) (s : mldsa.keccak.Stream)
  (omega : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len omega
  let i1 ← layout.Layout.sources layout1
  if i < i1
  then
    let (w, s1) ← glaze_lasting.pairs.draw_p s
    let b ←
      core.cmp.PartialEq.ne.trait_default
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp w
        moulin_core.field.Fp.ZERO
    if b
    then let omega1 ← alloc.vec.Vec.push omega w
         ok (cont (s1, omega1))
    else ok (cont (s1, omega))
  else ok (done omega)

/-- [glaze_lasting_levers::claims::words]: loop 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.words_loop1
  (layout1 : layout.Layout) (s : mldsa.keccak.Stream)
  (omega : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (s1, omega1) => claims.words_loop1.body layout1 s1 omega1)
    (s, omega)

/-- [glaze_lasting_levers::claims::words]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.words
  (layout1 : layout.Layout) (view : Array Std.U8 64#usize) (lane : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 108#u8, 97#u8, 110#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice view)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let i ← lift (UScalar.cast .U8 lane)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let s3 ← mldsa.keccak.Xof.finish x2
  let (s4, psi) ←
    claims.words_loop0 layout1 s3 (alloc.vec.Vec.new moulin_core.field.Fp)
  let omega ←
    claims.words_loop1 layout1 s4 (alloc.vec.Vec.new moulin_core.field.Fp)
  ok (psi, omega)

/-- [glaze_lasting_levers::claims::no_square]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.no_square (x : moulin_core.field.Fp) : Result Bool := do
  let b ←
    core.cmp.PartialEq.ne.trait_default
      moulin_core.field.Fp.Insts.CoreCmpPartialEqFp x moulin_core.field.Fp.ZERO
  if b
  then
    let o ← moulin_core.field.Fp.inverse_root x
    ok (core.option.Option.is_none o)
  else ok false

/-- [glaze_lasting_levers::claims::root]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.root (x : moulin_core.field.Fp) : Result moulin_core.field.Fp := do
  let o ← moulin_core.field.Fp.inverse_root x
  match o with
  | none => ok moulin_core.field.Fp.ZERO
  | some inverse =>
    moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul inverse x

/-- [glaze_lasting_levers::claims::places]: loop body 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.places_loop0.body
  (odd : Slice Bool) (sources : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (place : alloc.vec.Vec Std.Usize)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (place, next))
  | some j =>
    let b ← Slice.index_usize odd j
    if b
    then
      let i ← sources + j
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) place i
      let next1 ← next + 1#usize
      let place1 := index_mut_back next
      ok (cont (iter1, place1, next1))
    else ok (cont (iter1, place, next))

/-- [glaze_lasting_levers::claims::places]: loop 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.places_loop0
  (iter : core.ops.range.Range Std.Usize) (odd : Slice Bool)
  (sources : Std.Usize) (place : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, place1, next1) => claims.places_loop0.body odd sources iter1
      place1 next1)
    (iter, place, next)

/-- [glaze_lasting_levers::claims::places]: loop body 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.places_loop1.body
  (iter : core.ops.range.Range Std.Usize) (place : alloc.vec.Vec Std.Usize)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        place s
    if i = core.num.Usize.MAX
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) place s
      let next1 ← next + 1#usize
      let place1 := index_mut_back next
      ok (cont (iter1, place1, next1))
    else ok (cont (iter1, place, next))

/-- [glaze_lasting_levers::claims::places]: loop 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.places_loop1
  (iter : core.ops.range.Range Std.Usize) (place : alloc.vec.Vec Std.Usize)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, place1, next1) => claims.places_loop1.body iter1 place1 next1)
    (iter, place, next)

/-- [glaze_lasting_levers::claims::places]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.places
  (layout1 : layout.Layout) (odd : Slice Bool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let sources ← layout.Layout.sources layout1
  let i ← layout.Layout.squares layout1
  let place ← alloc.vec.from_elem core.clone.CloneUsize core.num.Usize.MAX i
  let i1 := Slice.len odd
  let (place1, next) ←
    claims.places_loop0 { start := 0#usize, «end» := i1 } odd sources place
      0#usize
  let i2 := alloc.vec.Vec.len place1
  claims.places_loop1 { start := 0#usize, «end» := i2 } place1 next

/-- [glaze_lasting_levers::claims::reduced]: loop body 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.reduced_loop0.body
  (w : Slice moulin_core.field.Fp) (omega : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (psi : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) × (alloc.vec.Vec
    moulin_core.field.Fp)) ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp))) × (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (forms, psi))
  | some s =>
    let f ← Slice.index_usize omega s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (s, f) ] : Array
        (Std.Usize × moulin_core.field.Fp) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let forms1 ← alloc.vec.Vec.push forms ret
    let f1 ← Slice.index_usize w s
    let f2 ← Slice.index_usize omega s
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← Slice.index_usize omega s
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let psi1 ← alloc.vec.Vec.push psi f5
    ok (cont (iter1, forms1, psi1))

/-- [glaze_lasting_levers::claims::reduced]: loop 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.reduced_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice moulin_core.field.Fp)
  (omega : Slice moulin_core.field.Fp)
  (forms : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (psi : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) ×
    (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, forms1, psi1) => claims.reduced_loop0.body w omega iter1
      forms1 psi1)
    (iter, forms, psi)

/-- [glaze_lasting_levers::claims::reduced]: loop body 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.reduced_loop1_loop0.body
  (w : Slice moulin_core.field.Fp) (n : Std.Usize)
  (c : alloc.vec.Vec moulin_core.field.Fp) (s : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (known : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done known)
  | some r =>
    let f ← Slice.index_usize w r
    let i ← n * r
    let i1 ← i + s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i2 ← n * r
    let i3 ← i2 + t
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c i3
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f3
    let known1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add known f4
    ok (cont (iter1, known1))

/-- [glaze_lasting_levers::claims::reduced]: loop 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.reduced_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice moulin_core.field.Fp)
  (n : Std.Usize) (c : alloc.vec.Vec moulin_core.field.Fp) (s : Std.Usize)
  (t : Std.Usize) (known : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, known1) => claims.reduced_loop1_loop0.body w n c s t iter1
      known1)
    (iter, known)

/-- [glaze_lasting_levers::claims::reduced]: loop body 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.reduced_loop1.body
  (g : Slice moulin_core.field.Fp) (w : Slice moulin_core.field.Fp)
  (omega : Slice moulin_core.field.Fp) (n : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (c : alloc.vec.Vec moulin_core.field.Fp)
  (forms : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (psi : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp))) × (alloc.vec.Vec moulin_core.field.Fp))
    ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) ×
    (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (forms, psi))
  | some x =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 3#usize)) pairs x
    let s ← Array.index_usize a 0#usize
    let t ← Array.index_usize a 1#usize
    let known ←
      claims.reduced_loop1_loop0 { start := 0#usize, «end» := s } w n c s t
        moulin_core.field.Fp.ZERO
    let f ← Slice.index_usize w s
    let f1 ← Slice.index_usize omega s
    let half ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f2 ← Slice.index_usize g x
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 known
    let value ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 known
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add half half
    let f5 ← moulin_core.field.Fp.inv f4
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul value f5
    let i ← n * s
    let i1 ← i + t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c i1
    let (v, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) forms s
    let c1 := index_mut_back f6
    let i2 ← n * s
    let i3 ← i2 + t
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c1 i3
    let v1 ← alloc.vec.Vec.push v (t, f7)
    let f8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) psi t
    let f9 ← Slice.index_usize w s
    let i4 ← n * s
    let i5 ← i4 + t
    let f10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c1 i5
    let f11 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f9 f10
    let i6 ← n * s
    let i7 ← i6 + t
    let f12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) c1 i7
    let f13 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f11 f12
    let f14 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 f13
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) psi t
    let psi1 := index_mut_back2 f14
    let forms1 := index_mut_back1 v1
    ok (cont (iter1, c1, forms1, psi1))

/-- [glaze_lasting_levers::claims::reduced]: loop 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.reduced_loop1
  (iter : core.ops.range.Range Std.Usize) (g : Slice moulin_core.field.Fp)
  (w : Slice moulin_core.field.Fp) (omega : Slice moulin_core.field.Fp)
  (n : Std.Usize) (pairs : alloc.vec.Vec (Array Std.Usize 3#usize))
  (c : alloc.vec.Vec moulin_core.field.Fp)
  (forms : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (psi : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) ×
    (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, c1, forms1, psi1) => claims.reduced_loop1.body g w omega n
      pairs iter1 c1 forms1 psi1)
    (iter, c, forms, psi)

/-- [glaze_lasting_levers::claims::reduced]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.reduced
  (layout1 : layout.Layout) (g : Slice moulin_core.field.Fp)
  (w : Slice moulin_core.field.Fp) (omega : Slice moulin_core.field.Fp) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) ×
    (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let n ← layout.Layout.sources layout1
  let pairs ← program.crosses layout1
  let i ← n * n
  let c ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let (forms, psi) ←
    claims.reduced_loop0 { start := 0#usize, «end» := n } w omega
      (alloc.vec.Vec.new (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
      (alloc.vec.Vec.new moulin_core.field.Fp)
  let i1 := alloc.vec.Vec.len pairs
  claims.reduced_loop1 { start := 0#usize, «end» := i1 } g w omega n pairs c
    forms psi

/-- [glaze_lasting_levers::claims::lane]: loop body 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop0_loop0.body
  (formulas : Slice moulin_core.field.Fp) (words : Slice moulin_core.field.Fp)
  (width : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i
    let f1 ← Slice.index_usize words j
    let i1 ← j * width
    let i2 ← i1 + i
    let f2 ← Slice.index_usize formulas i2
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i
    let sum1 := index_mut_back f4
    ok (cont (iter1, sum1))

/-- [glaze_lasting_levers::claims::lane]: loop 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (formulas : Slice moulin_core.field.Fp) (words : Slice moulin_core.field.Fp)
  (width : Std.Usize) (sum : alloc.vec.Vec moulin_core.field.Fp)
  (j : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, sum1) => claims.lane_loop0_loop0.body formulas words width j
      iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_levers::claims::lane]: loop body 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop0.body
  (formulas : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (words : Slice moulin_core.field.Fp) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (total : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × moulin_core.field.Fp) ((alloc.vec.Vec
    moulin_core.field.Fp) × moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, total))
  | some j =>
    let sum1 ←
      claims.lane_loop0_loop0 { start := 0#usize, «end» := width } formulas
        words width sum j
    let f ← Slice.index_usize words j
    let f1 ← Slice.index_usize opened j
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let total1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add total f2
    ok (cont (iter1, sum1, total1))

/-- [glaze_lasting_levers::claims::lane]: loop 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop0
  (iter : core.ops.range.Range Std.Usize)
  (formulas : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (words : Slice moulin_core.field.Fp) (width : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (total : moulin_core.field.Fp) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, sum1, total1) => claims.lane_loop0.body formulas opened words
      width iter1 sum1 total1)
    (iter, sum, total)

/-- [glaze_lasting_levers::claims::lane]: loop body 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop1.body
  (all : Std.Usize) (sum : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let i ← all + 2#usize
    let i1 ← i + j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i1
    let b ← claims.no_square f
    let i2 ← lift (UScalar.cast_fromBool .Usize b)
    let count1 ← count + i2
    ok (cont (iter1, count1))

/-- [glaze_lasting_levers::claims::lane]: loop 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop1
  (iter : core.ops.range.Range Std.Usize) (all : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => claims.lane_loop1.body all sum iter1 count1)
    (iter, count)

/-- [glaze_lasting_levers::claims::lane]: loop body 3:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop2.body
  (times : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul times f
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i
    let sum1 := index_mut_back f1
    ok (cont (iter1, sum1))

/-- [glaze_lasting_levers::claims::lane]: loop 3:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop2
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (times : moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, sum1) => claims.lane_loop2.body times iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_levers::claims::lane]: loop body 4:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop3.body
  (all : Std.Usize) (sum : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (odd : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done odd)
  | some j =>
    let i ← all + 2#usize
    let i1 ← i + j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i1
    let b ← claims.no_square f
    let odd1 ← alloc.vec.Vec.push odd b
    ok (cont (iter1, odd1))

/-- [glaze_lasting_levers::claims::lane]: loop 4:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop3
  (iter : core.ops.range.Range Std.Usize) (all : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (odd : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, odd1) => claims.lane_loop3.body all sum iter1 odd1)
    (iter, odd)

/-- [glaze_lasting_levers::claims::lane]: loop body 5:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop4.body
  (layout1 : layout.Layout) (place : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        place s
    let f ← claims.weight layout1 i
    let w1 ← alloc.vec.Vec.push w f
    ok (cont (iter1, w1))

/-- [glaze_lasting_levers::claims::lane]: loop 5:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop4
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (place : alloc.vec.Vec Std.Usize) (w : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, w1) => claims.lane_loop4.body layout1 place iter1 w1)
    (iter, w)

/-- [glaze_lasting_levers::claims::lane]: loop body 6:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop5.body
  (squares : Slice moulin_core.field.Fp)
  (psi : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (constant : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constant)
  | some s =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) psi s
    let f1 ← Slice.index_usize squares s
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let constant1 ←
      moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add constant f2
    ok (cont (iter1, constant1))

/-- [glaze_lasting_levers::claims::lane]: loop 6:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop5
  (iter : core.ops.range.Range Std.Usize)
  (squares : Slice moulin_core.field.Fp)
  (psi : alloc.vec.Vec moulin_core.field.Fp) (constant : moulin_core.field.Fp)
  :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, constant1) => claims.lane_loop5.body squares psi iter1
      constant1)
    (iter, constant)

/-- [glaze_lasting_levers::claims::lane]: loop body 7:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop6.body
  (sources : Std.Usize) (all : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (odd : alloc.vec.Vec Bool)
  («over» : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some j =>
    let i ← all + 2#usize
    let i1 ← i + j
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i1
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) odd j
    let g1 ←
      if b
      then moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul g «over»
      else ok g
    let scale ← claims.root g1
    let i2 ← sources + j
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (i2, scale) ] : Array
        (Std.Usize × moulin_core.field.Fp) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let forms1 ← alloc.vec.Vec.push forms ret
    ok (cont (iter1, forms1))

/-- [glaze_lasting_levers::claims::lane]: loop 7:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop6
  (iter : core.ops.range.Range Std.Usize) (sources : Std.Usize)
  (all : Std.Usize) (sum : alloc.vec.Vec moulin_core.field.Fp)
  (odd : alloc.vec.Vec Bool) («over» : moulin_core.field.Fp)
  (forms : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, forms1) => claims.lane_loop6.body sources all sum odd «over»
      iter1 forms1)
    (iter, forms)

/-- [glaze_lasting_levers::claims::lane]: loop body 8:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.lane_loop7.body
  (sum : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (linear : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done linear)
  | some s =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum s
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f
    let linear1 ← alloc.vec.Vec.push linear f1
    ok (cont (iter1, linear1))

/-- [glaze_lasting_levers::claims::lane]: loop 8:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.lane_loop7
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp)
  (linear : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, linear1) => claims.lane_loop7.body sum iter1 linear1)
    (iter, linear)

/-- [glaze_lasting_levers::claims::lane]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.lane
  (layout1 : layout.Layout) (formulas : Slice moulin_core.field.Fp)
  (squares : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (words : Slice moulin_core.field.Fp) (omega : Slice moulin_core.field.Fp) :
  Result claims.Lane
  := do
  let sources ← layout.Layout.sources layout1
  let masks ← layout.Layout.impl.masks layout1
  let all ← layout.Layout.squares layout1
  let i := Slice.len formulas
  let i1 ← masks + 1#usize
  let width ← i / i1
  let sum ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO width
  let i2 ← masks + 1#usize
  let (sum1, total) ←
    claims.lane_loop0 { start := 0#usize, «end» := i2 } formulas opened words
      width sum moulin_core.field.Fp.ZERO
  let count ←
    claims.lane_loop1 { start := 0#usize, «end» := masks } all sum1 0#usize
  let i3 ← layout.Layout.sevens layout1
  let times ← if count > i3
              then claims.SEVEN
              else ok moulin_core.field.Fp.ONE
  let sum2 ← claims.lane_loop2 { start := 0#usize, «end» := width } sum1 times
  let odd := alloc.vec.Vec.with_capacity Bool masks
  let odd1 ←
    claims.lane_loop3 { start := 0#usize, «end» := masks } all sum2 odd
  let s := alloc.vec.Vec.deref odd1
  let place ← claims.places layout1 s
  let w := alloc.vec.Vec.with_capacity moulin_core.field.Fp sources
  let f ← claims.SEVEN
  let «over» ← moulin_core.field.Fp.inv f
  let w1 ←
    claims.lane_loop4 { start := 0#usize, «end» := sources } layout1 place w
  let i4 ← all + 2#usize
  let i5 ← i4 + masks
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) sum2 { start := i5 }
  let s2 := alloc.vec.Vec.deref w1
  let (forms, psi) ← claims.reduced layout1 s1 s2 omega
  let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul times total
  let i6 ← all + 1#usize
  let f2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) sum2 i6
  let constant ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
  let constant1 ←
    claims.lane_loop5 { start := 0#usize, «end» := sources } squares psi
      constant
  let forms1 ←
    claims.lane_loop6 { start := 0#usize, «end» := masks } sources all sum2
      odd1 «over» forms
  let i7 ← all + 1#usize
  let linear := alloc.vec.Vec.with_capacity moulin_core.field.Fp i7
  let i8 ← all + 1#usize
  let linear1 ← claims.lane_loop7 { start := 0#usize, «end» := i8 } sum2 linear
  ok { forms := forms1, place, linear := linear1, constant := constant1 }

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::count]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.Lanes.count (layout1 : layout.Layout) : Result Std.Usize := do
  let i ← layout.Layout.squares layout1
  claims.LANES * i

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::new]: loop body 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.new_loop0_loop0_loop0.body
  (layout1 : layout.Layout) (k : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp))) (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some x =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × moulin_core.field.Fp))) v s
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) v1 x
    let i1 ← layout.Layout.source layout1 k i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × moulin_core.field.Fp))) v s
    let (_, f) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) v2 x
    let terms1 ← alloc.vec.Vec.push terms (i1, f)
    ok (cont (iter1, terms1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::new]: loop 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.new_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (k : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (s : Std.Usize) (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, terms1) => claims.Lanes.new_loop0_loop0_loop0.body layout1 k v
      s iter1 terms1)
    (iter, terms)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::new]: loop body 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.new_loop0_loop0.body
  (layout1 : layout.Layout) (k : Std.Usize) (group : Std.Usize) (l : Std.Usize)
  (lane : claims.Lane) (iter : core.ops.range.Range Std.Usize)
  (differences : alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
  moulin_core.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))) ((alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) × claims.Lane))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (differences, lane))
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        lane.place s
    let i1 ← layout.Layout.spare layout1 group l i
    let f ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (i1, f) ] : Array
        (Std.Usize × moulin_core.field.Fp) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × moulin_core.field.Fp))) lane.forms s
    let i2 := alloc.vec.Vec.len v
    let terms ←
      claims.Lanes.new_loop0_loop0_loop0 { start := 0#usize, «end» := i2 }
        layout1 k lane.forms s ret
    let differences1 ← alloc.vec.Vec.push differences terms
    ok (cont (iter1, differences1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::new]: loop 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (k : Std.Usize) (group : Std.Usize)
  (differences : alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
  moulin_core.field.Fp))) (l : Std.Usize) (lane : claims.Lane) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))) ×
    claims.Lane)
  := do
  loop
    (fun (iter1, differences1) => claims.Lanes.new_loop0_loop0.body layout1 k
      group l lane iter1 differences1)
    (iter, differences)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::new]: loop body 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.new_loop0.body
  (layout1 : layout.Layout) (k : Std.Usize) (group : Std.Usize)
  (view : Array Std.U8 64#usize)
  (formulas : alloc.vec.Vec moulin_core.field.Fp)
  (squares : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (lanes : alloc.vec.Vec claims.Lane)
  (differences : alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
  moulin_core.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    claims.Lane) × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp)))) ((alloc.vec.Vec claims.Lane) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lanes, differences))
  | some l =>
    let (psi, omega) ← claims.words layout1 view l
    let s := alloc.vec.Vec.deref formulas
    let s1 := alloc.vec.Vec.deref psi
    let s2 := alloc.vec.Vec.deref omega
    let lane ← claims.lane layout1 s squares opened s1 s2
    let i ← layout.Layout.squares layout1
    let (differences1, lane1) ←
      claims.Lanes.new_loop0_loop0 { start := 0#usize, «end» := i } layout1 k
        group differences l lane
    let lanes1 ← alloc.vec.Vec.push lanes lane1
    ok (cont (iter1, lanes1, differences1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::new]: loop 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.new_loop0
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (k : Std.Usize) (group : Std.Usize) (view : Array Std.U8 64#usize)
  (formulas : alloc.vec.Vec moulin_core.field.Fp)
  (lanes : alloc.vec.Vec claims.Lane)
  (differences : alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
  moulin_core.field.Fp))) (squares : Slice moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fp) :
  Result ((alloc.vec.Vec claims.Lane) × (alloc.vec.Vec (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp))))
  := do
  loop
    (fun (iter1, lanes1, differences1) => claims.Lanes.new_loop0.body layout1 k
      group view formulas squares opened iter1 lanes1 differences1)
    (iter, lanes, differences)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::new]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.Lanes.new
  (layout1 : layout.Layout) (far : Std.U64) (record : program.Record)
  (k : Std.Usize) (group : Std.Usize) (view : Array Std.U8 64#usize) :
  Result claims.Lanes
  := do
  let formulas ← program.formulas layout1 far record k
  let lanes := alloc.vec.Vec.with_capacity claims.Lane claims.LANES
  let i ← claims.Lanes.count layout1
  let differences :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (Std.Usize ×
      moulin_core.field.Fp)) i
  let squares ← program.Record.squares_of record layout1 k
  let opened ← program.Record.opened_of record layout1 k
  let (lanes1, differences1) ←
    claims.Lanes.new_loop0 { start := 0#usize, «end» := claims.LANES } layout1
      k group view formulas lanes differences squares opened
  ok { coin := k, group, differences := differences1, lanes := lanes1 }

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::shares]: loop body 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.shares_loop0_loop0.body
  (slots : Slice moulin_core.field.Fp) (x : Std.Usize)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v x
    let (_, f1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms i
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) terms i
    let f2 ← Slice.index_usize slots i1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 x
    let v2 := index_mut_back f4
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::shares]: loop 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.shares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (x : Std.Usize) (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.shares_loop0_loop0.body slots x terms
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::shares]: loop body 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.shares_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (slots : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let terms ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × moulin_core.field.Fp))) v x
    let i := alloc.vec.Vec.len terms
    let out1 ←
      claims.Lanes.shares_loop0_loop0 { start := 0#usize, «end» := i } slots
        out x terms
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::shares]: loop 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.shares_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (slots : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.shares_loop0.body v slots iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::shares]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.Lanes.shares
  (self : claims.Lanes) (slots : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len self.differences
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
  let i1 := alloc.vec.Vec.len v1
  claims.Lanes.shares_loop0 { start := 0#usize, «end» := i1 } self.differences
    slots out

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop body 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (sums : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.check.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.check.Claim)) (alloc.vec.Vec glaze_lasting.check.Claim))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × moulin_core.field.Fp))) v x
    let v2 ←
      alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize ×
        moulin_core.field.Fp)) v1
    let f ← Slice.index_usize sums x
    let out1 ←
      alloc.vec.Vec.push out ({ terms := v2, value := f } :
        glaze_lasting.check.Claim)
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop 0:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)))
  (sums : Slice moulin_core.field.Fp)
  (out : alloc.vec.Vec glaze_lasting.check.Claim) :
  Result (alloc.vec.Vec glaze_lasting.check.Claim)
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.claims_loop0.body v sums iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop body 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop1.body
  (i : Std.Usize) (layout1 : layout.Layout)
  (lambda : Array moulin_core.field.Fp 4#usize)
  (link : Array moulin_core.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.check.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.check.Claim)) (layout.Layout × (alloc.vec.Vec
    glaze_lasting.check.Claim)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (layout1, out))
  | some j =>
    let i1 ← i / layout1.per_block
    let mu ← layout.Layout.mu layout1 i1 j
    let u ← layout.Layout.plain layout1 i
    let f ← Array.index_usize lambda j
    let y ←
      lift (Std.Array.to_slice
        (Array.make 2#usize [ (mu, moulin_core.field.Fp.ONE), (u, f) ] : Array
        (Std.Usize × moulin_core.field.Fp) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f1 ← Array.index_usize link j
    let out1 ←
      alloc.vec.Vec.push out ({ terms := ret, value := f1 } :
        glaze_lasting.check.Claim)
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop 1:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (layout1 : layout.Layout) (lambda : Array moulin_core.field.Fp 4#usize)
  (link : Array moulin_core.field.Fp 4#usize)
  (out : alloc.vec.Vec glaze_lasting.check.Claim) :
  Result (layout.Layout × (alloc.vec.Vec glaze_lasting.check.Claim))
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.claims_loop1.body i layout1 lambda link
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop body 3:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop2_loop0.body
  (i : Std.Usize) (layout1 : layout.Layout)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp))) (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some s =>
    let i1 ← layout.Layout.source layout1 i s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v s
    let terms1 ← alloc.vec.Vec.push terms (i1, f)
    ok (cont (iter1, terms1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop 3:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (layout1 : layout.Layout) (v : alloc.vec.Vec moulin_core.field.Fp)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, terms1) => claims.Lanes.claims_loop2_loop0.body i layout1 v
      iter1 terms1)
    (iter, terms)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop body 4:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop2_loop1.body
  (i : Std.Usize) (layout1 : layout.Layout) (sums : Slice moulin_core.field.Fp)
  (all : Std.Usize) (l : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (value : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp)) × moulin_core.field.Fp) ((alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp)) × moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (terms, value))
  | some s =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let f ← claims.weight layout1 i1
    let i2 ← l * all
    let i3 ← i2 + s
    let f1 ← Slice.index_usize sums i3
    let weighed ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let i5 ← layout.Layout.spare layout1 i l i4
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add weighed weighed
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f2
    let terms1 ← alloc.vec.Vec.push terms (i5, f3)
    let i6 ← l * all
    let i7 ← i6 + s
    let f4 ← Slice.index_usize sums i7
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul weighed f4
    let value1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add value f5
    ok (cont (iter1, terms1, value1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop 4:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop2_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (layout1 : layout.Layout) (sums : Slice moulin_core.field.Fp)
  (all : Std.Usize) (l : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (value : moulin_core.field.Fp) :
  Result ((alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) ×
    moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, terms1, value1) => claims.Lanes.claims_loop2_loop1.body i
      layout1 sums all l v iter1 terms1 value1)
    (iter, terms, value)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop body 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec claims.Lane)
  (layout1 : layout.Layout) (spare : Slice moulin_core.field.Fp)
  (sums : Slice moulin_core.field.Fp) (all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.check.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.check.Claim)) (alloc.vec.Vec glaze_lasting.check.Claim))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let lane ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice claims.Lane) v
        l
    let i2 ← 2#usize * all
    let i3 ← i2 + 2#usize
    let terms :=
      alloc.vec.Vec.with_capacity (Std.Usize × moulin_core.field.Fp) i3
    let i4 ← claims.LANES * i1
    let i5 ← i4 + l
    let f ← Slice.index_usize spare i5
    let value ←
      moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f lane.constant
    let i6 ← all + 1#usize
    let terms1 ←
      claims.Lanes.claims_loop2_loop0 { start := 0#usize, «end» := i6 } i
        layout1 lane.linear terms
    let (terms2, value1) ←
      claims.Lanes.claims_loop2_loop1 { start := 0#usize, «end» := all } i1
        layout1 sums all l lane.place terms1 value
    let i7 ← layout.Layout.spare_plain layout1 i1 l
    let f1 ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let terms3 ← alloc.vec.Vec.push terms2 (i7, f1)
    let out1 ←
      alloc.vec.Vec.push out ({ terms := terms3, value := value1 } :
        glaze_lasting.check.Claim)
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]: loop 2:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.claims.Lanes.claims_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec claims.Lane) (layout1 : layout.Layout)
  (spare : Slice moulin_core.field.Fp) (sums : Slice moulin_core.field.Fp)
  (all : Std.Usize) (out : alloc.vec.Vec glaze_lasting.check.Claim) :
  Result (alloc.vec.Vec glaze_lasting.check.Claim)
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.claims_loop2.body i i1 v layout1 spare
      sums all iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::claims::{glaze_lasting_levers::claims::Lanes}::claims]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.Lanes.claims
  (self : claims.Lanes) (layout1 : layout.Layout)
  (spare : Slice moulin_core.field.Fp) (sums : Slice moulin_core.field.Fp)
  (lambda : Array moulin_core.field.Fp 4#usize)
  (link : Array moulin_core.field.Fp 4#usize) :
  Result (alloc.vec.Vec glaze_lasting.check.Claim)
  := do
  let all ← layout.Layout.squares layout1
  let i := Slice.len sums
  let i1 ← i + 4#usize
  let i2 ← i1 + claims.LANES
  let out := alloc.vec.Vec.with_capacity glaze_lasting.check.Claim i2
  let i3 := alloc.vec.Vec.len self.differences
  let out1 ←
    claims.Lanes.claims_loop0 { start := 0#usize, «end» := i3 }
      self.differences sums out
  let (layout2, out2) ←
    claims.Lanes.claims_loop1 { start := 0#usize, «end» := 4#usize } 
      self.coin layout1 lambda link out1
  claims.Lanes.claims_loop2 { start := 0#usize, «end» := claims.LANES }
    self.coin self.group self.lanes layout2 spare sums all out2

end glaze_lasting_levers
