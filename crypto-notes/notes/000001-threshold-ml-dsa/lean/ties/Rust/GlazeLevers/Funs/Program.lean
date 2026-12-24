-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLevers.Types
import Rust.GlazeLevers.Models
import Rust.GlazeLevers.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::program::COMB_64]
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.program.COMB_64 : Array Std.U64 64#usize :=
  Array.make 64#usize [
    3927599708#u64, 5595215979#u64, 12514039749#u64, 16092576927#u64,
    21287963256#u64, 26442310687#u64, 30651793590#u64, 36192126143#u64,
    40822341555#u64, 45770255273#u64, 51165414621#u64, 55795028112#u64,
    61254744501#u64, 66345627256#u64, 71396116803#u64, 76988152972#u64,
    81948559695#u64, 87545822628#u64, 92902238229#u64, 98225135647#u64,
    104002659922#u64, 109240124282#u64, 115135851100#u64, 120618759588#u64,
    126386346587#u64, 132254029521#u64, 137876483739#u64, 144058564421#u64,
    149668864465#u64, 156025111199#u64, 161763337717#u64, 168193232056#u64,
    174135333480#u64, 180606126440#u64, 186768261392#u64, 193293010640#u64,
    199662070964#u64, 206270417459#u64, 212828097776#u64, 219548891480#u64,
    226282457750#u64, 233138147200#u64, 240042357285#u64, 247049431230#u64,
    254124962263#u64, 261296086854#u64, 268547495021#u64, 275893429296#u64,
    283327671593#u64, 290858528207#u64, 298484119827#u64, 306210092729#u64,
    314036704317#u64, 321968475312#u64, 330006782045#u64, 338155764558#u64,
    346417425720#u64, 354795942030#u64, 363293637968#u64, 371915102266#u64,
    380662532120#u64, 389541882352#u64, 398552782642#u64, 407713757321#u64
    ]

/-- [glaze_lasting_levers::program::JOINS]
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.program.JOINS : Array (Array Std.Usize 3#usize) 5#usize :=
  Array.make 5#usize [
    Array.make 3#usize [ 7#usize, 4#usize, 3#usize ],
    Array.make 3#usize [ 11#usize, 8#usize, 3#usize ],
    Array.make 3#usize [ 13#usize, 8#usize, 5#usize ],
    Array.make 3#usize [ 14#usize, 8#usize, 6#usize ],
    Array.make 3#usize [ 15#usize, 5#usize, 10#usize ]
    ]

/-- [glaze_lasting_levers::program::LOW]
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.program.LOW : Std.Usize := 23#usize

/-- [glaze_lasting_levers::program::HIGH]
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.program.HIGH : Result Std.Usize := program.LOW + 8#usize

/-- [glaze_lasting_levers::program::TERMS]
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.program.TERMS : Result Std.Usize := do let i ← program.HIGH
                                                                       i + 16#usize

/-- [glaze_lasting_levers::program::on_products]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.on_products_loop0_loop0.body
  (bit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some s =>
    let i ← lift (s &&& bit)
    if i != 0#usize
    then
      let f ← Slice.index_usize values s
      let i1 ← lift (s ^^^ bit)
      let f1 ← Slice.index_usize values i1
      let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let s1 ← Slice.update values s f2
      ok (cont (iter1, s1))
    else ok (cont (iter1, values))

/-- [glaze_lasting_levers::program::on_products]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.on_products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (bit : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => program.on_products_loop0_loop0.body bit iter1
      values1)
    (iter, values)

/-- [glaze_lasting_levers::program::on_products]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.on_products_loop0.body
  (values : Slice moulin_core.field.Fp) (bit : Std.Usize) :
  Result (ControlFlow ((Slice moulin_core.field.Fp) × Std.Usize) (Slice
    moulin_core.field.Fp))
  := do
  let i := Slice.len values
  if bit < i
  then
    let i1 := Slice.len values
    let values1 ←
      program.on_products_loop0_loop0 { start := 0#usize, «end» := i1 } values
        bit
    let bit1 ← bit * 2#usize
    ok (cont (values1, bit1))
  else ok (done values)

/-- [glaze_lasting_levers::program::on_products]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.on_products_loop0
  (values : Slice moulin_core.field.Fp) (bit : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (values1, bit1) => program.on_products_loop0.body values1 bit1)
    (values, bit)

/-- [glaze_lasting_levers::program::on_products]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.program.on_products
  (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  program.on_products_loop0 values 1#usize

/-- [glaze_lasting_levers::program::forms]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.forms_loop0_loop0.body
  (table : Slice Std.U64) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (c : Array moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    moulin_core.field.Fp 8#usize)) (Array moulin_core.field.Fp 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some l =>
    let i ← 8#usize * h
    let i1 ← l + i
    let i2 ← Slice.index_usize table i1
    let i3 ← lift (UScalar.hcast .I64 i2)
    let f ← moulin_core.field.Fp.from_i64 i3
    let a ← Array.update c l f
    ok (cont (iter1, a))

/-- [glaze_lasting_levers::program::forms]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.forms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (h : Std.Usize) (c : Array moulin_core.field.Fp 8#usize) :
  Result (Array moulin_core.field.Fp 8#usize)
  := do
  loop
    (fun (iter1, c1) => program.forms_loop0_loop0.body table h iter1 c1)
    (iter, c)

/-- [glaze_lasting_levers::program::forms]: loop body 2:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.forms_loop0_loop1.body
  (c : Array moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))) (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out set
    let (v, index_mut_back1) ← Array.index_mut_usize a 0#usize
    let f ← Array.index_usize c set
    let v1 ← alloc.vec.Vec.push v f
    let a1 := index_mut_back1 v1
    let out1 := index_mut_back a1
    let (a2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out1 set
    let (v2, index_mut_back3) ← Array.index_mut_usize a2 1#usize
    let f1 ← Array.index_usize c set
    let f2 ← Array.index_usize c set
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let v3 ← alloc.vec.Vec.push v2 f3
    let a3 := index_mut_back3 v3
    let v4 := index_mut_back2 a3
    ok (cont (iter1, v4))

/-- [glaze_lasting_levers::program::forms]: loop 2:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.forms_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (c : Array moulin_core.field.Fp 8#usize) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  loop
    (fun (iter1, out1) => program.forms_loop0_loop1.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::forms]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.forms_loop0.body
  (table : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))) (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let c := Array.repeat 8#usize moulin_core.field.Fp.ZERO
    let c1 ←
      program.forms_loop0_loop0 { start := 0#usize, «end» := 8#usize } table h
        c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut c1)
    let s1 ← program.on_products s
    let c2 := to_slice_mut_back s1
    let out1 ←
      program.forms_loop0_loop1 { start := 0#usize, «end» := 8#usize } out c2
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::forms]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.forms_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  loop
    (fun (iter1, out1) => program.forms_loop0.body table iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::forms]: loop body 3:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.forms_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))) (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out set
    let (v, index_mut_back1) ← Array.index_mut_usize a 0#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← program.on_products s
    let v1 := deref_mut_back s1
    let a1 := index_mut_back1 v1
    let out1 := index_mut_back a1
    let (a2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out1 set
    let (v2, index_mut_back3) ← Array.index_mut_usize a2 1#usize
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 ← program.on_products s2
    let v3 := deref_mut_back1 s3
    let a3 := index_mut_back3 v3
    let v4 := index_mut_back2 a3
    ok (cont (iter1, v4))

/-- [glaze_lasting_levers::program::forms]: loop 3:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.forms_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  loop
    (fun (iter1, out1) => program.forms_loop1.body iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::forms]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.forms
  (table : Slice Std.U64) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize
      (core.clone.CloneallocvecVec moulin_core.field.Fp.Insts.CoreCloneClone))
      (Array.make 2#usize [
        alloc.vec.Vec.new moulin_core.field.Fp, alloc.vec.Vec.new
        moulin_core.field.Fp
        ]) 8#usize
  let i := Slice.len table
  let i1 ← i / 8#usize
  let out1 ← program.forms_loop0 { start := 0#usize, «end» := i1 } table out
  program.forms_loop1 { start := 0#usize, «end» := 8#usize } out1

/-- [glaze_lasting_levers::program::forms_of]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.forms_of
  (index : Std.Usize) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  if index = 6#usize
  then let s ← lift (Array.to_slice program.COMB_64)
       program.forms s
  else let s ← lift (Array.to_slice glaze.tables.COMB)
       program.forms s

/-- [glaze_lasting_levers::program::upper]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.upper_loop.body
  (chain1 : Std.Usize) (far : Std.U64) (unit : moulin_core.field.Fp)
  (low : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  (before : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    moulin_core.field.Fp) 2#usize) × moulin_core.field.Fp) (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.hcast .I64 far)
    let f ← moulin_core.field.Fp.from_i64 i1
    let i2 ← lift (UScalar.hcast .I64 low)
    let f1 ← moulin_core.field.Fp.from_i64 i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul unit f1
    let last ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f2
    let i3 ← low + i
    let value ←
      if i3 = chain1
      then ok last
      else
        do
        let i4 ← lift (UScalar.hcast .I64 i)
        let f3 ← moulin_core.field.Fp.from_i64 i4
        moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul unit f3
    let (v, index_mut_back) ← Array.index_mut_usize out 0#usize
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub value before
    let v1 ← alloc.vec.Vec.push v f3
    let out1 := index_mut_back v1
    let (v2, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul value value
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul before before
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 f5
    let v3 ← alloc.vec.Vec.push v2 f6
    let a := index_mut_back1 v3
    ok (cont (iter1, a, value))

/-- [glaze_lasting_levers::program::upper]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.upper_loop
  (iter : core.ops.range.Range Std.Usize) (chain1 : Std.Usize) (far : Std.U64)
  (unit : moulin_core.field.Fp) (low : Std.Usize)
  (out : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  (before : moulin_core.field.Fp) :
  Result (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  := do
  loop
    (fun (iter1, out1, before1) => program.upper_loop.body chain1 far unit low
      iter1 out1 before1)
    (iter, out, before)

/-- [glaze_lasting_levers::program::upper]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.upper
  (chain1 : Std.Usize) (far : Std.U64) :
  Result (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  := do
  let i ← glaze.params.UNITS_PER_LN2
  let i1 ← lift (UScalar.hcast .I64 i)
  let unit ← moulin_core.field.Fp.from_i64 i1
  let low ← core.num.Usize.div_ceil chain1 2#usize
  let i2 ← chain1 - low
  let i3 ← i2 + 1#usize
  program.upper_loop { start := 1#usize, «end» := i3 } chain1 far unit low
    (Array.make 2#usize [
      alloc.vec.Vec.new moulin_core.field.Fp, alloc.vec.Vec.new
      moulin_core.field.Fp
      ]) moulin_core.field.Fp.ZERO

/-- [glaze_lasting_levers::program::and]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.and
  (x : Std.Usize) (y : Std.Usize) (target : Std.Usize) :
  Result program.Times
  := do
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         (x, moulin_core.field.Fp.ONE), (y, moulin_core.field.Fp.ONE)
         ] : Array (Std.Usize × moulin_core.field.Fp) 2#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let y2 ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         (x, moulin_core.field.Fp.ONE), (y, moulin_core.field.Fp.ONE)
         ] : Array (Std.Usize × moulin_core.field.Fp) 2#usize))
  let ret1 := alloc.slice.Slice.into_vec y2
  ok { sum := ret, squares := ret1, target }

/-- [glaze_lasting_levers::program::with]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.with_loop.body
  (first : Std.Usize) (factors : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp))) (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let f ← Slice.index_usize factors i
    let out1 ← alloc.vec.Vec.push out (i1, f)
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::with]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.with_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (factors : Slice moulin_core.field.Fp)
  (out : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.with_loop.body first factors iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::with]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.with
  (x : Std.Usize) (first : Std.Usize) (factors : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [ (x, moulin_core.field.Fp.ONE) ] : Array (Std.Usize
      × moulin_core.field.Fp) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len factors
  program.with_loop { start := 0#usize, «end» := i } first factors ret

/-- [glaze_lasting_levers::program::join_round]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.join_round
  (chain1 : Std.Usize) (tree : Bool) : Result Std.Usize := do
  let half ← core.num.Usize.div_ceil chain1 2#usize
  if tree
  then
    let i ← half - 1#usize
    let i1 ← core.num.Usize.ilog2 i
    let i2 ← lift (UScalar.cast .Usize i1)
    i2 + 2#usize
  else ok half

/-- [glaze_lasting_levers::program::halves]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.halves_loop0_loop0.body
  (round : Std.Usize) (d : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tree : Bool)
  (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    program.Times)) (Bool × (alloc.vec.Vec program.Times)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tree, out))
  | some i =>
    let (out1, iter2) ←
      if tree
      then
        do
        let i1 ← i >>> d
        let i2 ← lift (i1 &&& 1#usize)
        let v ←
          if i2 = 1#usize
          then
            do
            let i3 ← i >>> d
            let i4 ← i3 <<< d
            let i5 ← «from» + i4
            let i6 ← i5 - 1#usize
            let i7 ← «from» + i
            let i8 ← «from» + i
            let t ← program.and i6 i7 i8
            alloc.vec.Vec.push out t
          else ok out
        ok (v, iter1)
      else ok (out, iter1)
    if tree
    then ok (cont (iter2, true, out1))
    else
      if i = round
      then
        let i1 ← «from» + i
        let i2 ← i1 - 1#usize
        let i3 ← «from» + i
        let i4 ← «from» + i
        let t ← program.and i2 i3 i4
        let out2 ← alloc.vec.Vec.push out1 t
        ok (cont (iter2, false, out2))
      else ok (cont (iter2, false, out1))

/-- [glaze_lasting_levers::program::halves]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.halves_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (tree : Bool) (round : Std.Usize)
  (out : alloc.vec.Vec program.Times) (d : Std.Usize) («from» : Std.Usize) :
  Result (Bool × (alloc.vec.Vec program.Times))
  := do
  loop
    (fun (iter1, tree1, out1) => program.halves_loop0_loop0.body round d «from»
      iter1 tree1 out1)
    (iter, tree, out)

/-- [glaze_lasting_levers::program::halves]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.halves_loop0.body
  (chain1 : Std.Usize) (round : Std.Usize) (half : Std.Usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.I32) (tree : Bool)
  (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Bool × (alloc.vec.Vec
    program.Times)) (Bool × (alloc.vec.Vec program.Times)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (tree, out))
  | some h =>
    let («from», len) ←
      if h = 0#i32
      then ok (0#usize, half)
      else do
           let i ← chain1 - half
           ok (half, i)
    let (tree1, out1) ←
      program.halves_loop0_loop0 { start := 1#usize, «end» := len } tree round
        out d «from»
    ok (cont (iter1, tree1, out1))

/-- [glaze_lasting_levers::program::halves]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.halves_loop0
  (iter : core.ops.range.Range Std.I32) (chain1 : Std.Usize) (tree : Bool)
  (round : Std.Usize) (out : alloc.vec.Vec program.Times) (half : Std.Usize)
  (d : Std.Usize) :
  Result (Bool × (alloc.vec.Vec program.Times))
  := do
  loop
    (fun (iter1, tree1, out1) => program.halves_loop0.body chain1 round half d
      iter1 tree1 out1)
    (iter, tree, out)

/-- [glaze_lasting_levers::program::halves]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.halves
  (chain1 : Std.Usize) (tree : Bool) (far : Std.U64) (round : Std.Usize)
  (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  let half ← core.num.Usize.div_ceil chain1 2#usize
  let d ← round - 1#usize
  let (tree1, out1) ←
    program.halves_loop0 { start := 0#i32, «end» := 2#i32 } chain1 tree round
      out half d
  let i ← program.join_round chain1 tree1
  if round = i
  then
    let c ← program.upper chain1 far
    let i1 ← half - 1#usize
    let v ← Array.index_usize c 0#usize
    let s := alloc.vec.Vec.deref v
    let v1 ← program.with i1 half s
    let i2 ← half - 1#usize
    let v2 ← Array.index_usize c 1#usize
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← program.with i2 half s1
    let i3 ← program.TERMS
    alloc.vec.Vec.push out1 ({ sum := v1, squares := v3, target := i3 } :
      program.Times)
  else ok out1

/-- [glaze_lasting_levers::program::points]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.points_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize program.JOINS j
    let i ← Array.index_usize a 1#usize
    let i1 ← program.HIGH
    let i2 ← i1 + i
    let a1 ← Array.index_usize program.JOINS j
    let i3 ← Array.index_usize a1 2#usize
    let i4 ← program.HIGH
    let i5 ← i4 + i3
    let a2 ← Array.index_usize program.JOINS j
    let i6 ← Array.index_usize a2 0#usize
    let i7 ← program.HIGH
    let i8 ← i7 + i6
    let t ← program.and i2 i5 i8
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::points]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.points_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop0.body iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::points]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.points_loop1.body
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← program.LOW + set
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v ← Array.index_usize a 0#usize
    let s := alloc.vec.Vec.deref v
    let i1 ← program.HIGH
    let sum ← program.with i i1 s
    let i2 ← program.LOW + set
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v1 ← Array.index_usize a1 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let i3 ← program.HIGH
    let squares ← program.with i2 i3 s1
    let i4 ← program.TERMS
    let i5 ← i4 + set
    let out1 ←
      alloc.vec.Vec.push out ({ sum, squares, target := i5 } : program.Times)
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::points]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.points_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times)
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop1.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::points]: loop body 2:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.points_loop2.body
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← program.LOW + set
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v ← Array.index_usize a 0#usize
    let s := alloc.vec.Vec.deref v
    let i1 ← program.HIGH
    let sum ← program.with i i1 s
    let i2 ← program.LOW + set
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v1 ← Array.index_usize a1 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let i3 ← program.HIGH
    let squares ← program.with i2 i3 s1
    let i4 ← program.TERMS
    let i5 ← i4 + set
    let out1 ←
      alloc.vec.Vec.push out ({ sum, squares, target := i5 } : program.Times)
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::points]: loop 2:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.points_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times)
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop2.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::points]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.points
  (index : Std.Usize) (round : Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  if round = 2#usize
  then
    let i ← program.LOW + 3#usize
    let i1 ← program.LOW + 4#usize
    let i2 ← program.LOW + 7#usize
    let t ← program.and i i1 i2
    let out1 ← alloc.vec.Vec.push out t
    let i3 ← index - 6#usize
    let i4 ← 4#usize * i3
    let i5 ← 1#usize + i4
    let out2 ← program.points_loop0 { start := 0#usize, «end» := i5 } out1
    if round = 3#usize
    then
      let c ← program.forms_of index
      program.points_loop1 { start := 1#usize, «end» := 8#usize } out2 c
    else ok out2
  else
    if round = 3#usize
    then
      let c ← program.forms_of index
      program.points_loop2 { start := 1#usize, «end» := 8#usize } out c
    else ok out

/-- [glaze_lasting_levers::program::rounds]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.rounds_loop.body
  (chain1 : Std.Usize) (index : Std.Usize) (tree : Bool) (far : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec program.Times)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec program.Times))) (alloc.vec.Vec (alloc.vec.Vec
    program.Times)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some round =>
    let now ←
      program.halves chain1 tree far round (alloc.vec.Vec.new program.Times)
    let now1 ← program.points index round now
    let out1 ← alloc.vec.Vec.push out now1
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::rounds]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.rounds_loop
  (iter : core.ops.range.Range Std.Usize) (chain1 : Std.Usize)
  (index : Std.Usize) (tree : Bool) (far : Std.U64)
  (out : alloc.vec.Vec (alloc.vec.Vec program.Times)) :
  Result (alloc.vec.Vec (alloc.vec.Vec program.Times))
  := do
  loop
    (fun (iter1, out1) => program.rounds_loop.body chain1 index tree far iter1
      out1)
    (iter, out)

/-- [glaze_lasting_levers::program::rounds]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.rounds
  (chain1 : Std.Usize) (index : Std.Usize) (tree : Bool) (far : Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec program.Times))
  := do
  let join ← program.join_round chain1 tree
  let i ← if join > 3#usize
          then join + 1#usize
          else ok 4#usize
  program.rounds_loop { start := 2#usize, «end» := i } chain1 index tree far
    (alloc.vec.Vec.new (alloc.vec.Vec program.Times))

/-- [glaze_lasting_levers::program::asked]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.asked_loop.body
  (all : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) all r
    let i := alloc.vec.Vec.len v
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::asked]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.asked_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.asked_loop.body all iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::asked]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.asked
  (chain1 : Std.Usize) (index : Std.Usize) (tree : Bool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let all ← program.rounds chain1 index tree 0#u64
  let i := alloc.vec.Vec.len all
  program.asked_loop { start := 0#usize, «end» := i } all (alloc.vec.Vec.new
    Std.Usize)

end glaze_lasting_levers
