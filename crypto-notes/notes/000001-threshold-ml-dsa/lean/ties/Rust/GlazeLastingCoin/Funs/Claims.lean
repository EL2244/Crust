-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingCoin.Types
import Rust.GlazeLastingCoin.Funs.Layout
import Rust.GlazeLastingCoin.Funs.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::claims::words]: loop body 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.words_loop0.body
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
    let (f, s1) ← pairs.draw_p s
    let psi1 ← alloc.vec.Vec.push psi f
    ok (cont (s1, psi1))
  else ok (done (s, psi))

/-- [glaze_lasting::claims::words]: loop 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.words_loop0
  (layout1 : layout.Layout) (s : mldsa.keccak.Stream)
  (psi : alloc.vec.Vec moulin_core.field.Fp) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (s1, psi1) => claims.words_loop0.body layout1 s1 psi1)
    (s, psi)

/-- [glaze_lasting::claims::words]: loop body 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.words_loop1.body
  (layout1 : layout.Layout) (s : mldsa.keccak.Stream)
  (omega : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len omega
  let i1 ← layout.Layout.sources layout1
  if i < i1
  then
    let (w, s1) ← pairs.draw_p s
    let b ←
      core.cmp.PartialEq.ne.trait_default
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp w
        moulin_core.field.Fp.ZERO
    if b
    then let omega1 ← alloc.vec.Vec.push omega w
         ok (cont (s1, omega1))
    else ok (cont (s1, omega))
  else ok (done omega)

/-- [glaze_lasting::claims::words]: loop 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.words_loop1
  (layout1 : layout.Layout) (s : mldsa.keccak.Stream)
  (omega : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (s1, omega1) => claims.words_loop1.body layout1 s1 omega1)
    (s, omega)

/-- [glaze_lasting::claims::words]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.words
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

/-- [glaze_lasting::claims::no_square]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.no_square (x : moulin_core.field.Fp) : Result Bool := do
  let b ←
    core.cmp.PartialEq.ne.trait_default
      moulin_core.field.Fp.Insts.CoreCmpPartialEqFp x moulin_core.field.Fp.ZERO
  if b
  then
    let o ← moulin_core.field.Fp.inverse_root x
    ok (core.option.Option.is_none o)
  else ok false

/-- [glaze_lasting::claims::root]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.root (x : moulin_core.field.Fp) : Result moulin_core.field.Fp := do
  let o ← moulin_core.field.Fp.inverse_root x
  match o with
  | none => ok moulin_core.field.Fp.ZERO
  | some inverse =>
    moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul inverse x

/-- [glaze_lasting::claims::places]: loop body 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.places_loop0.body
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

/-- [glaze_lasting::claims::places]: loop 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.places_loop0
  (iter : core.ops.range.Range Std.Usize) (odd : Slice Bool)
  (sources : Std.Usize) (place : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, place1, next1) => claims.places_loop0.body odd sources iter1
      place1 next1)
    (iter, place, next)

/-- [glaze_lasting::claims::places]: loop body 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.places_loop1.body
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

/-- [glaze_lasting::claims::places]: loop 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.places_loop1
  (iter : core.ops.range.Range Std.Usize) (place : alloc.vec.Vec Std.Usize)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, place1, next1) => claims.places_loop1.body iter1 place1 next1)
    (iter, place, next)

/-- [glaze_lasting::claims::places]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.places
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

/-- [glaze_lasting::claims::lane]: loop body 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.lane_loop0_loop0.body
  (forms : Slice moulin_core.field.Fp) (psi : Slice moulin_core.field.Fp)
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
    let f1 ← Slice.index_usize psi j
    let i1 ← j * width
    let i2 ← i1 + i
    let f2 ← Slice.index_usize forms i2
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i
    let sum1 := index_mut_back f4
    ok (cont (iter1, sum1))

/-- [glaze_lasting::claims::lane]: loop 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.lane_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (forms : Slice moulin_core.field.Fp)
  (psi : Slice moulin_core.field.Fp) (width : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (j : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, sum1) => claims.lane_loop0_loop0.body forms psi width j iter1
      sum1)
    (iter, sum)

/-- [glaze_lasting::claims::lane]: loop body 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.lane_loop0.body
  (forms : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (psi : Slice moulin_core.field.Fp) (width : Std.Usize)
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
      claims.lane_loop0_loop0 { start := 0#usize, «end» := width } forms psi
        width sum j
    let f ← Slice.index_usize psi j
    let f1 ← Slice.index_usize opened j
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let total1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add total f2
    ok (cont (iter1, sum1, total1))

/-- [glaze_lasting::claims::lane]: loop 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.lane_loop0
  (iter : core.ops.range.Range Std.Usize) (forms : Slice moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fp) (psi : Slice moulin_core.field.Fp)
  (width : Std.Usize) (sum : alloc.vec.Vec moulin_core.field.Fp)
  (total : moulin_core.field.Fp) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, sum1, total1) => claims.lane_loop0.body forms opened psi width
      iter1 sum1 total1)
    (iter, sum, total)

/-- [glaze_lasting::claims::lane]: loop body 2:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.lane_loop1.body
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

/-- [glaze_lasting::claims::lane]: loop 2:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.lane_loop1
  (iter : core.ops.range.Range Std.Usize) (all : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => claims.lane_loop1.body all sum iter1 count1)
    (iter, count)

/-- [glaze_lasting::claims::lane]: loop body 3:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.lane_loop2.body
  (all : Std.Usize) (sum : alloc.vec.Vec moulin_core.field.Fp)
  (times : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (odd : alloc.vec.Vec Bool) :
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
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul times f
    let b ← claims.no_square f1
    let odd1 ← alloc.vec.Vec.push odd b
    ok (cont (iter1, odd1))

/-- [glaze_lasting::claims::lane]: loop 3:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.lane_loop2
  (iter : core.ops.range.Range Std.Usize) (all : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (times : moulin_core.field.Fp)
  (odd : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, odd1) => claims.lane_loop2.body all sum times iter1 odd1)
    (iter, odd)

/-- [glaze_lasting::claims::lane]: loop body 4:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.lane_loop3.body
  (layout1 : layout.Layout) (squares : Slice moulin_core.field.Fp)
  (omega : Slice moulin_core.field.Fp) (place : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (constant : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constant)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        place s
    let f ← claims.weight layout1 i
    let f1 ← Slice.index_usize omega s
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← Slice.index_usize omega s
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f3
    let f5 ← Slice.index_usize squares s
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f5
    let constant1 ←
      moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add constant f6
    ok (cont (iter1, constant1))

/-- [glaze_lasting::claims::lane]: loop 4:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.lane_loop3
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (squares : Slice moulin_core.field.Fp) (omega : Slice moulin_core.field.Fp)
  (place : alloc.vec.Vec Std.Usize) (constant : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, constant1) => claims.lane_loop3.body layout1 squares omega
      place iter1 constant1)
    (iter, constant)

/-- [glaze_lasting::claims::lane]: loop body 5:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.lane_loop4.body
  (all : Std.Usize) (sum : alloc.vec.Vec moulin_core.field.Fp)
  (times : moulin_core.field.Fp) (odd : alloc.vec.Vec Bool)
  («over» : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (scale : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scale)
  | some j =>
    let i ← all + 2#usize
    let i1 ← i + j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sum i1
    let g ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul times f
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) odd j
    if b
    then
      let g1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul g «over»
      let f1 ← claims.root g1
      let scale1 ← alloc.vec.Vec.push scale f1
      ok (cont (iter1, scale1))
    else
      let f1 ← claims.root g
      let scale1 ← alloc.vec.Vec.push scale f1
      ok (cont (iter1, scale1))

/-- [glaze_lasting::claims::lane]: loop 5:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.lane_loop4
  (iter : core.ops.range.Range Std.Usize) (all : Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (times : moulin_core.field.Fp)
  (odd : alloc.vec.Vec Bool) (scale : alloc.vec.Vec moulin_core.field.Fp)
  («over» : moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, scale1) => claims.lane_loop4.body all sum times odd «over» iter1
      scale1)
    (iter, scale)

/-- [glaze_lasting::claims::lane]: loop body 6:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.lane_loop5.body
  (sum : alloc.vec.Vec moulin_core.field.Fp) (times : moulin_core.field.Fp)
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
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul times f
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f1
    let linear1 ← alloc.vec.Vec.push linear f2
    ok (cont (iter1, linear1))

/-- [glaze_lasting::claims::lane]: loop 6:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.lane_loop5
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec moulin_core.field.Fp) (times : moulin_core.field.Fp)
  (linear : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, linear1) => claims.lane_loop5.body sum times iter1 linear1)
    (iter, linear)

/-- [glaze_lasting::claims::lane]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.lane
  (layout1 : layout.Layout) (forms : Slice moulin_core.field.Fp)
  (squares : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (psi : Slice moulin_core.field.Fp) (omega : Slice moulin_core.field.Fp) :
  Result claims.Lane
  := do
  let sources ← layout.Layout.sources layout1
  let masks ← layout.Layout.impl.masks layout1
  let all ← layout.Layout.squares layout1
  let i ← all + 2#usize
  let width ← i + masks
  let sum ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO width
  let i1 ← masks + 1#usize
  let (sum1, total) ←
    claims.lane_loop0 { start := 0#usize, «end» := i1 } forms opened psi width
      sum moulin_core.field.Fp.ZERO
  let count ←
    claims.lane_loop1 { start := 0#usize, «end» := masks } all sum1 0#usize
  let i2 ← layout.Layout.sevens layout1
  let times ← if count > i2
              then claims.SEVEN
              else ok moulin_core.field.Fp.ONE
  let odd := alloc.vec.Vec.with_capacity Bool masks
  let odd1 ←
    claims.lane_loop2 { start := 0#usize, «end» := masks } all sum1 times odd
  let s := alloc.vec.Vec.deref odd1
  let place ← claims.places layout1 s
  let scale ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone omega
  let f ← claims.SEVEN
  let «over» ← moulin_core.field.Fp.inv f
  let i3 ← all + 1#usize
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) sum1 i3
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub total f1
  let constant ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul times f2
  let constant1 ←
    claims.lane_loop3 { start := 0#usize, «end» := sources } layout1 squares
      omega place constant
  let scale1 ←
    claims.lane_loop4 { start := 0#usize, «end» := masks } all sum1 times odd1
      scale «over»
  let i4 ← all + 1#usize
  let linear := alloc.vec.Vec.with_capacity moulin_core.field.Fp i4
  let i5 ← all + 1#usize
  let linear1 ←
    claims.lane_loop5 { start := 0#usize, «end» := i5 } sum1 times linear
  ok { scale := scale1, place, linear := linear1, constant := constant1 }

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::new]: loop body 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.new_loop.body
  (layout1 : layout.Layout) (group : Std.Usize) (view : Array Std.U8 64#usize)
  (forms : alloc.vec.Vec moulin_core.field.Fp)
  (squares : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (lanes1 : alloc.vec.Vec claims.Lane)
  (spare : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    claims.Lane) × (Array Std.Usize 5#usize)) ((alloc.vec.Vec claims.Lane) ×
    (Array Std.Usize 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lanes1, spare))
  | some l =>
    let (psi, omega) ← claims.words layout1 view l
    let s := alloc.vec.Vec.deref forms
    let s1 := alloc.vec.Vec.deref psi
    let s2 := alloc.vec.Vec.deref omega
    let l1 ← claims.lane layout1 s squares opened s1 s2
    let lanes2 ← alloc.vec.Vec.push lanes1 l1
    let i ← layout.Layout.spare layout1 group l 0#usize
    let a ← Array.update spare l i
    ok (cont (iter1, lanes2, a))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::new]: loop 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.new_loop
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (group : Std.Usize) (view : Array Std.U8 64#usize)
  (forms : alloc.vec.Vec moulin_core.field.Fp)
  (lanes1 : alloc.vec.Vec claims.Lane) (spare : Array Std.Usize 5#usize)
  (squares : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  :
  Result ((alloc.vec.Vec claims.Lane) × (Array Std.Usize 5#usize))
  := do
  loop
    (fun (iter1, lanes2, spare1) => claims.Lanes.new_loop.body layout1 group
      view forms squares opened iter1 lanes2 spare1)
    (iter, lanes1, spare)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::new]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.Lanes.new
  (layout1 : layout.Layout) (far : Std.U64) (record : program.Record)
  (k : Std.Usize) (group : Std.Usize) (view : Array Std.U8 64#usize) :
  Result claims.Lanes
  := do
  let forms ← program.formulas layout1 far record k
  let spare := Array.repeat 5#usize 0#usize
  let i ← layout.Layout.sources layout1
  let i1 ← k * i
  let squares ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) record.squares { start := i1 }
  let i2 ← layout.Layout.impl.masks layout1
  let i3 ← i2 + 1#usize
  let i4 ← k * i3
  let opened ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) record.opened { start := i4 }
  let (lanes1, spare1) ←
    claims.Lanes.new_loop { start := 0#usize, «end» := claims.LANES } layout1
      group view forms (alloc.vec.Vec.new claims.Lane) spare squares opened
  let i5 ← layout.Layout.source layout1 k 0#usize
  ok { coin := k, group, first := i5, spare := spare1, lanes := lanes1 }

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::count]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.Lanes.count (layout1 : layout.Layout) : Result Std.Usize := do
  let i ← layout.Layout.squares layout1
  claims.LANES * i

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::shares]: loop body 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.shares_loop0_loop0.body
  (i : Std.Usize) (a : Array Std.Usize 5#usize)
  (slots : Slice moulin_core.field.Fp) (l : Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (v1 : alloc.vec.Vec Std.Usize)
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
  | some s =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v s
    let i1 ← i + s
    let f1 ← Slice.index_usize slots i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i2 ← Array.index_usize a l
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        s
    let i4 ← i2 + i3
    let f3 ← Slice.index_usize slots i4
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f4
    ok (cont (iter1, out1))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::shares]: loop 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.shares_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.Usize 5#usize) (slots : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (l : Std.Usize) (v : alloc.vec.Vec moulin_core.field.Fp)
  (v1 : alloc.vec.Vec Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.shares_loop0_loop0.body i a slots l v v1
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::shares]: loop body 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.shares_loop0.body
  (i : Std.Usize) (a : Array Std.Usize 5#usize) (v : alloc.vec.Vec claims.Lane)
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
  | some l =>
    let lane ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice claims.Lane) v
        l
    let i1 := alloc.vec.Vec.len lane.scale
    let out1 ←
      claims.Lanes.shares_loop0_loop0 { start := 0#usize, «end» := i1 } i a
        slots out l lane.scale lane.place
    ok (cont (iter1, out1))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::shares]: loop 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.shares_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.Usize 5#usize) (v : alloc.vec.Vec claims.Lane)
  (slots : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.shares_loop0.body i a v slots iter1
      out1)
    (iter, out)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::shares]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.Lanes.shares
  (self : claims.Lanes) (slots : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice claims.Lane)
      self.lanes 0#usize
  let i := alloc.vec.Vec.len l.scale
  let i1 ← claims.LANES * i
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  claims.Lanes.shares_loop0 { start := 0#usize, «end» := claims.LANES }
    self.first self.spare self.lanes slots out

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::equation]: loop body 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.equation_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec moulin_core.field.Fp)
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
    let i1 ← i + s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v s
    let terms1 ← alloc.vec.Vec.push terms (i1, f)
    ok (cont (iter1, terms1))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::equation]: loop 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.equation_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, terms1) => claims.Lanes.equation_loop0.body i v iter1 terms1)
    (iter, terms)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::equation]: loop body 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.equation_loop1.body
  (a : Array Std.Usize 5#usize) (layout1 : layout.Layout)
  (sums : Slice moulin_core.field.Fp) (l : Std.Usize) (all : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let f ← claims.weight layout1 i
    let i1 ← l * all
    let i2 ← i1 + s
    let f1 ← Slice.index_usize sums i2
    let weighed ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i3 ← Array.index_usize a l
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let i5 ← i3 + i4
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add weighed weighed
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f2
    let terms1 ← alloc.vec.Vec.push terms (i5, f3)
    let i6 ← l * all
    let i7 ← i6 + s
    let f4 ← Slice.index_usize sums i7
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul weighed f4
    let value1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add value f5
    ok (cont (iter1, terms1, value1))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::equation]: loop 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.equation_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 5#usize)
  (layout1 : layout.Layout) (sums : Slice moulin_core.field.Fp) (l : Std.Usize)
  (all : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (value : moulin_core.field.Fp) :
  Result ((alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) ×
    moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, terms1, value1) => claims.Lanes.equation_loop1.body a layout1
      sums l all v iter1 terms1 value1)
    (iter, terms, value)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::equation]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.Lanes.equation
  (self : claims.Lanes) (layout1 : layout.Layout) (record : program.Record)
  (sums : Slice moulin_core.field.Fp) (l : Std.Usize) :
  Result check.Claim
  := do
  let all ← layout.Layout.squares layout1
  let lane ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice claims.Lane)
      self.lanes l
  let i ← 2#usize * all
  let i1 ← i + 2#usize
  let terms :=
    alloc.vec.Vec.with_capacity (Std.Usize × moulin_core.field.Fp) i1
  let i2 ← claims.LANES * self.group
  let i3 ← i2 + l
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) record.spare i3
  let value ←
    moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f lane.constant
  let i4 ← all + 1#usize
  let terms1 ←
    claims.Lanes.equation_loop0 { start := 0#usize, «end» := i4 } self.first
      lane.linear terms
  let (terms2, value1) ←
    claims.Lanes.equation_loop1 { start := 0#usize, «end» := all } self.spare
      layout1 sums l all lane.place terms1 value
  let i5 ← Array.index_usize self.spare l
  let i6 ← i5 + all
  let f1 ←
    moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
  let terms3 ← alloc.vec.Vec.push terms2 (i6, f1)
  ok { terms := terms3, value := value1 }

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::claims]: loop body 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.claims_loop0.body
  (self : claims.Lanes) (sums : Slice moulin_core.field.Fp) (all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec check.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Claim)) (claims.Lanes × (alloc.vec.Vec check.Claim)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some x =>
    let i ← x / all
    let lane ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice claims.Lane)
        self.lanes i
    let s ← x % all
    let i1 ← self.first + s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) lane.scale s
    let i2 ← x / all
    let i3 ← Array.index_usize self.spare i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        lane.place s
    let i5 ← i3 + i4
    let f1 ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ (i1, f), (i5, f1) ] :
        Array (Std.Usize × moulin_core.field.Fp) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f2 ← Slice.index_usize sums x
    let out1 ←
      alloc.vec.Vec.push out ({ terms := ret, value := f2 } : check.Claim)
    ok (cont (iter1, out1))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::claims]: loop 0:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.claims_loop0
  (iter : core.ops.range.Range Std.Usize) (self : claims.Lanes)
  (sums : Slice moulin_core.field.Fp) (all : Std.Usize)
  (out : alloc.vec.Vec check.Claim) :
  Result (claims.Lanes × (alloc.vec.Vec check.Claim))
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.claims_loop0.body self sums all iter1
      out1)
    (iter, out)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::claims]: loop body 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.claims_loop1.body
  (self : claims.Lanes) (layout1 : layout.Layout)
  (lambda : Array moulin_core.field.Fp 4#usize)
  (link : Array moulin_core.field.Fp 4#usize) (all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec check.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Claim)) (claims.Lanes × layout.Layout × (alloc.vec.Vec check.Claim)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, layout1, out))
  | some j =>
    let i ← self.coin / layout1.per_block
    let mu ← layout.Layout.mu layout1 i j
    let i1 ← self.first + all
    let f ← Array.index_usize lambda j
    let y ←
      lift (Std.Array.to_slice
        (Array.make 2#usize [ (mu, moulin_core.field.Fp.ONE), (i1, f) ] : Array
        (Std.Usize × moulin_core.field.Fp) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f1 ← Array.index_usize link j
    let out1 ←
      alloc.vec.Vec.push out ({ terms := ret, value := f1 } : check.Claim)
    ok (cont (iter1, out1))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::claims]: loop 1:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.claims_loop1
  (iter : core.ops.range.Range Std.Usize) (self : claims.Lanes)
  (layout1 : layout.Layout) (lambda : Array moulin_core.field.Fp 4#usize)
  (link : Array moulin_core.field.Fp 4#usize) (all : Std.Usize)
  (out : alloc.vec.Vec check.Claim) :
  Result (claims.Lanes × layout.Layout × (alloc.vec.Vec check.Claim))
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.claims_loop1.body self layout1 lambda
      link all iter1 out1)
    (iter, out)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::claims]: loop body 2:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.claims.Lanes.claims_loop2.body
  (self : claims.Lanes) (layout1 : layout.Layout) (record : program.Record)
  (sums : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec check.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Claim)) (alloc.vec.Vec check.Claim))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let c ← claims.Lanes.equation self layout1 record sums l
    let out1 ← alloc.vec.Vec.push out c
    ok (cont (iter1, out1))

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::claims]: loop 2:
    Source: 'glaze/lasting/src/claims.rs' -/
@[rust_loop]
def _root_.glaze_lasting.claims.Lanes.claims_loop2
  (iter : core.ops.range.Range Std.Usize) (self : claims.Lanes)
  (layout1 : layout.Layout) (record : program.Record)
  (sums : Slice moulin_core.field.Fp) (out : alloc.vec.Vec check.Claim) :
  Result (alloc.vec.Vec check.Claim)
  := do
  loop
    (fun (iter1, out1) => claims.Lanes.claims_loop2.body self layout1 record
      sums iter1 out1)
    (iter, out)

/-- [glaze_lasting::claims::{glaze_lasting::claims::Lanes}::claims]:
    Source: 'glaze/lasting/src/claims.rs' -/
def _root_.glaze_lasting.claims.Lanes.claims
  (self : claims.Lanes) (layout1 : layout.Layout) (record : program.Record)
  (sums : Slice moulin_core.field.Fp)
  (lambda : Array moulin_core.field.Fp 4#usize)
  (link : Array moulin_core.field.Fp 4#usize) :
  Result (alloc.vec.Vec check.Claim)
  := do
  let all ← layout.Layout.squares layout1
  let i := Slice.len sums
  let i1 ← i + 4#usize
  let i2 ← i1 + claims.LANES
  let out := alloc.vec.Vec.with_capacity check.Claim i2
  let i3 ← claims.LANES * all
  let (self1, out1) ←
    claims.Lanes.claims_loop0 { start := 0#usize, «end» := i3 } self sums all
      out
  let (self2, layout2, out2) ←
    claims.Lanes.claims_loop1 { start := 0#usize, «end» := 4#usize } self1
      layout1 lambda link all out1
  claims.Lanes.claims_loop2 { start := 0#usize, «end» := claims.LANES } self2
    layout2 record sums out2

end glaze_lasting
