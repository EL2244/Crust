-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingRing.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::code::choose]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.choose_loop.body
  (n : Std.U64) (k : Std.U64) (out : Std.U64) (i : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64) Std.U64)
  := do
  if i < k
  then
    let i1 ← n - i
    let i2 ← out * i1
    let i3 ← i + 1#u64
    let out1 ← i2 / i3
    let i4 ← i + 1#u64
    ok (cont (out1, i4))
  else ok (done out)

/-- [glaze_lasting::code::choose]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.choose_loop
  (n : Std.U64) (k : Std.U64) (out : Std.U64) (i : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (out1, i1) => code.choose_loop.body n k out1 i1)
    (out, i)

/-- [glaze_lasting::code::choose]:
    Source: 'glaze/lasting/src/code.rs' -/
@[reducible]
def _root_.glaze_lasting.code.choose (n : Std.U64) (k : Std.U64) : Result Std.U64 := do
  code.choose_loop n k 1#u64 0#u64

/-- [glaze_lasting::code::weight]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.weight
  (m : Std.Usize) (j : Std.Usize) (x : Std.Usize) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← i - 1#u64
  let i2 ← lift (UScalar.cast .U64 j)
  let i3 ← i2 - 1#u64
  let i4 ← code.choose i1 i3
  let i5 ← x - j
  let i6 ← i5 - 1#usize
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← m - j
  let i9 ← lift (UScalar.cast .U64 i8)
  let i10 ← code.choose i7 i9
  i4 * i10

/-- [glaze_lasting::code::weights]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.weights_loop.body
  {M : Std.Usize} {C : Std.Usize} (out : Array (Array Std.U64 M) C)
  (i : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U64 M) C) × Std.Usize) (Array (Array
    Std.U64 M) C))
  := do
  let i1 ← M * C
  if i < i1
  then
    let i2 ← i % M
    let i3 ← i2 + 1#usize
    let i4 ← M + 1#usize
    let i5 ← i / M
    let i6 ← i4 + i5
    let i7 ← code.weight M i3 i6
    let i8 ← i / M
    let i9 ← i % M
    let (a, index_mut_back) ← Array.index_mut_usize out i8
    let a1 ← Array.update a i9 i7
    let i10 ← i + 1#usize
    let a2 := index_mut_back a1
    ok (cont (a2, i10))
  else ok (done out)

/-- [glaze_lasting::code::weights]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.weights_loop
  {M : Std.Usize} {C : Std.Usize} (out : Array (Array Std.U64 M) C)
  (i : Std.Usize) :
  Result (Array (Array Std.U64 M) C)
  := do
  loop
    (fun (out1, i1) => code.weights_loop.body out1 i1)
    (out, i)

/-- [glaze_lasting::code::weights]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.weights
  (M : Std.Usize) (C : Std.Usize) : Result (Array (Array Std.U64 M) C) := do
  let a := Array.repeat M 0#u64
  let out := Array.repeat C a
  code.weights_loop out 0#usize

/-- [glaze_lasting::code::FROM_ROW]
    Source: 'glaze/lasting/src/code.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.code.FROM_ROW : Result (Array (Array Std.U64 12#usize) 31#usize) :=
  code.weights 12#usize 31#usize

/-- [glaze_lasting::code::FROM_OPENED]
    Source: 'glaze/lasting/src/code.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.code.FROM_OPENED : Result (Array (Array Std.U64 23#usize) 8#usize) :=
  code.weights 23#usize 8#usize

/-- [glaze_lasting::code::TOTAL]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.TOTAL_loop.body
  (out : Array Std.U64 23#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 23#usize) × Std.Usize) (Array Std.U64
    23#usize))
  := do
  let i1 ← params.OPENED
  let i2 ← i1 * params.WIDTH
  if i < i2
  then
    let i3 ← i / params.WIDTH
    let i4 ← params.OPENED
    let i5 ← i4 - i3
    let i6 ← params.OPENED
    let i7 ← i6 + 1#usize
    let i8 ← i % params.WIDTH
    let i9 ← i7 + i8
    let i10 ← params.OPENED
    let i11 ← code.weight i10 i5 i9
    let i12 ← i / params.WIDTH
    let i13 ← Array.index_usize out i12
    let i14 ← i13 + i11
    let a ← Array.update out i12 i14
    let i15 ← i + 1#usize
    ok (cont (a, i15))
  else ok (done out)

/-- [glaze_lasting::code::TOTAL]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.TOTAL_loop
  (out : Array Std.U64 23#usize) (i : Std.Usize) :
  Result (Array Std.U64 23#usize)
  := do
  loop
    (fun (out1, i1) => code.TOTAL_loop.body out1 i1)
    (out, i)

/-- [glaze_lasting::code::TOTAL]
    Source: 'glaze/lasting/src/code.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.code.TOTAL : Result (Array Std.U64 23#usize) :=
  let out := Array.repeat 23#usize 0#u64
  code.TOTAL_loop out 0#usize

/-- [glaze_lasting::code::signed]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.signed_loop.body
  {M : Std.Usize} (values : Slice zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (Array zq.Zq M)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (Array zq.Zq M))) (moulin_core.secret.Secret
    (Array zq.Zq M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← M - 1#usize
    let i1 ← i - j
    let i2 ← lift (i1 &&& 1#usize)
    let z ←
      if i2 = 0#usize
      then Slice.index_usize values j
      else
        do
        let z1 ← Slice.index_usize values j
        zq.Zq.Insts.CoreOpsArithNegZq.neg z1
    let (a, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe M (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) out
    let a1 ← Array.update a j z
    let s := deref_mut_back a1
    ok (cont (iter1, s))

/-- [glaze_lasting::code::signed]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.signed_loop
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (values : Slice zq.Zq) (out : moulin_core.secret.Secret (Array zq.Zq M)) :
  Result (moulin_core.secret.Secret (Array zq.Zq M))
  := do
  loop
    (fun (iter1, out1) => code.signed_loop.body values iter1 out1)
    (iter, out)

/-- [glaze_lasting::code::signed]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.signed
  (M : Std.Usize) (values : Slice zq.Zq) :
  Result (moulin_core.secret.Secret (Array zq.Zq M))
  := do
  let a := Array.repeat M zq.Zq.ZERO
  let out ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe M
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a
  let i := Slice.len values
  code.signed_loop { start := 0#usize, «end» := i } values out

/-- [glaze_lasting::code::weighed]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.weighed_loop.body
  {M : Std.Usize} (signed : Array zq.Zq M) (sizes : Array Std.U64 M)
  (iter : core.ops.range.Range Std.Usize) (s : zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Sum) zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let z ← Array.index_usize signed j
    let i ← Array.index_usize sizes j
    let s1 ← zq.Sum.add_small s z i
    ok (cont (iter1, s1))

/-- [glaze_lasting::code::weighed]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.weighed_loop
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (signed : Array zq.Zq M) (sizes : Array Std.U64 M) (s : zq.Sum) :
  Result zq.Sum
  := do
  loop
    (fun (iter1, s1) => code.weighed_loop.body signed sizes iter1 s1)
    (iter, s)

/-- [glaze_lasting::code::weighed]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.weighed
  {M : Std.Usize} (signed : Array zq.Zq M) (sizes : Array Std.U64 M) :
  Result zq.Zq
  := do
  let s ←
    code.weighed_loop { start := 0#usize, «end» := M } signed sizes zq.Sum.ZERO
  zq.Sum.reduce s

/-- [glaze_lasting::code::{glaze_lasting::code::Table}::zero]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.Table.zero (rows : Std.Usize) : Result code.Table := do
  let i ← params.COLUMNS * rows
  let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  ok { rows, data := s }

/-- [glaze_lasting::code::{glaze_lasting::code::Table}::erase]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.Table.erase_loop.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : code.Table) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × code.Table)
    code.Table)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.data
    let i ← c * self.rows
    let i1 ← i + r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v
        i1
    let v1 := index_mut_back zq.Zq.ZERO
    let s := deref_mut_back v1
    ok (cont (iter1, { self with data := s }))

/-- [glaze_lasting::code::{glaze_lasting::code::Table}::erase]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.Table.erase_loop
  (iter : core.ops.range.Range Std.Usize) (self : code.Table) (r : Std.Usize) :
  Result code.Table
  := do
  loop
    (fun (iter1, self1) => code.Table.erase_loop.body r iter1 self1)
    (iter, self)

/-- [glaze_lasting::code::{glaze_lasting::code::Table}::erase]:
    Source: 'glaze/lasting/src/code.rs' -/
@[reducible]
def _root_.glaze_lasting.code.Table.erase
  (self : code.Table) (r : Std.Usize) : Result code.Table := do
  code.Table.erase_loop { start := 0#usize, «end» := params.COLUMNS } self r

/-- [glaze_lasting::code::{glaze_lasting::code::Table}::row]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.Table.row_loop.body
  (self : code.Table) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.data
    let i ← c * self.rows
    let i1 ← i + r
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v i1
    let a ← Array.update out c z
    ok (cont (iter1, a))

/-- [glaze_lasting::code::{glaze_lasting::code::Table}::row]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.Table.row_loop
  (iter : core.ops.range.Range Std.Usize) (self : code.Table) (r : Std.Usize)
  (out : Array zq.Zq 31#usize) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => code.Table.row_loop.body self r iter1 out1)
    (iter, out)

/-- [glaze_lasting::code::{glaze_lasting::code::Table}::row]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.Table.row
  (self : code.Table) (r : Std.Usize) : Result (Array zq.Zq 31#usize) := do
  let out := Array.repeat 31#usize zq.Zq.ZERO
  code.Table.row_loop { start := 0#usize, «end» := params.COLUMNS } self r out

/-- [glaze_lasting::code::encode]: loop body 1:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.encode_loop0_loop0.body
  (i : Std.Usize) (r : Std.Usize)
  (row : moulin_core.secret.Secret (Array zq.Zq 12#usize))
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some c =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 12#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) row
    let _ ← code.FROM_ROW
    let a1 ← code.FROM_ROW
    let a2 ← Array.index_usize a1 c
    let z ← code.weighed a a2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← c * i
    let i2 ← i1 + r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v
        i2
    let v1 := index_mut_back z
    let s1 := deref_mut_back v1
    ok (cont (iter1, s1))

/-- [glaze_lasting::code::encode]: loop 1:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.encode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (r : Std.Usize)
  (row : moulin_core.secret.Secret (Array zq.Zq 12#usize)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, s1) => code.encode_loop0_loop0.body i r row iter1 s1)
    (iter, s)

/-- [glaze_lasting::code::encode]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.encode_loop0.body
  (values : Slice zq.Zq) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some r =>
    let i1 ← r + 1#usize
    let «end» ←
      if i1 = i
      then ok (Slice.len values)
      else do
           let i2 ← r + 1#usize
           params.WIDTH * i2
    let i2 ← params.WIDTH * r
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) values { start := i2, «end» }
    let row ← code.signed 12#usize s1
    let s2 ←
      code.encode_loop0_loop0 { start := 0#usize, «end» := params.COLUMNS } i s
        r row
    ok (cont (iter1, s2))

/-- [glaze_lasting::code::encode]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice zq.Zq)
  (i : Std.Usize) (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, s1) => code.encode_loop0.body values i iter1 s1)
    (iter, s)

/-- [glaze_lasting::code::encode]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.encode (values : Slice zq.Zq) : Result code.Table := do
  let i := Slice.len values
  let i1 ← core.num.Usize.div_ceil i params.WIDTH
  let out ← code.Table.zero i1
  let s ←
    code.encode_loop0 { start := 0#usize, «end» := out.rows } values 
      out.rows out.data
  ok { out with data := s }

/-- [glaze_lasting::code::dot]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.dot_loop.body
  (weights : code.Table) (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (values : code.Table) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * values.rows
    let «at» ← i + first
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← c * weights.rows
    let i2 ← c + 1#usize
    let i3 ← i2 * weights.rows
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v
        { start := i1, «end» := i3 }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) values.data
    let i4 ← «at» + weights.rows
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v1
        { start := «at», «end» := i4 }
    let z ← zq.dot s1 s2
    let a ← Array.update out c z
    ok (cont (iter1, a))

/-- [glaze_lasting::code::dot]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.dot_loop
  (weights : code.Table) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) (values : code.Table)
  (first : Std.Usize) (out : Array zq.Zq 31#usize) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => code.dot_loop.body weights s values first iter1 out1)
    (iter, out)

/-- [glaze_lasting::code::dot]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.dot
  (weights : code.Table) (values : code.Table) (first : Std.Usize) :
  Result (Array zq.Zq 31#usize)
  := do
  let out := Array.repeat 31#usize zq.Zq.ZERO
  code.dot_loop weights { start := 0#usize, «end» := params.COLUMNS }
    weights.data values first out

/-- [glaze_lasting::code::encode_grouped]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.encode_grouped_loop0.body
  (iter : core.ops.range.Range Std.Usize) (turned : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some i =>
    let i1 ← 2#usize * i
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) turned
        i1
    let z1 ← zq.Zq.Insts.CoreOpsArithNegZq.neg z
    let i2 ← 2#usize * i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        turned i2
    let turned1 := index_mut_back z1
    ok (cont (iter1, turned1))

/-- [glaze_lasting::code::encode_grouped]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.encode_grouped_loop0
  (iter : core.ops.range.Range Std.Usize) (turned : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, turned1) => code.encode_grouped_loop0.body iter1 turned1)
    (iter, turned)

/-- [glaze_lasting::code::encode_grouped]: loop body 2:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.encode_grouped_loop1_loop0.body
  (turned : alloc.vec.Vec zq.Zq) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (four : Array zq.four.Four 12#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.four.Four
    12#usize)) (Array zq.four.Four 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some j =>
    let s := alloc.vec.Vec.deref turned
    let i ← zq.four.LANES * params.WIDTH
    let i1 ← i * g
    let i2 ← i1 + j
    let f ← zq.four.Four.gather s i2 params.WIDTH
    let a ← Array.update four j f
    ok (cont (iter1, a))

/-- [glaze_lasting::code::encode_grouped]: loop 2:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.encode_grouped_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (four : Array zq.four.Four 12#usize)
  (turned : alloc.vec.Vec zq.Zq) (g : Std.Usize) :
  Result (Array zq.four.Four 12#usize)
  := do
  loop
    (fun (iter1, four1) => code.encode_grouped_loop1_loop0.body turned g iter1
      four1)
    (iter, four)

/-- [glaze_lasting::code::encode_grouped]: loop body 4:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.encode_grouped_loop1_loop1_loop0.body
  (four : Array zq.four.Four 12#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : zq.four.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.four.Sums)
    zq.four.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let f ← Array.index_usize four j
    let a ← code.FROM_ROW
    let a1 ← Array.index_usize a c
    let i ← Array.index_usize a1 j
    let sums1 ← zq.four.Sums.add_small sums f i
    ok (cont (iter1, sums1))

/-- [glaze_lasting::code::encode_grouped]: loop 4:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.encode_grouped_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (four : Array zq.four.Four 12#usize)
  (c : Std.Usize) (sums : zq.four.Sums) :
  Result zq.four.Sums
  := do
  loop
    (fun (iter1, sums1) => code.encode_grouped_loop1_loop1_loop0.body four c
      iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::code::encode_grouped]: loop body 3:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.encode_grouped_loop1_loop1.body
  (groups : Std.Usize) (four : Array zq.four.Four 12#usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (data : alloc.vec.Vec zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    zq.four.Four)) (alloc.vec.Vec zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some c =>
    let sums ←
      code.encode_grouped_loop1_loop1_loop0
        { start := 0#usize, «end» := params.WIDTH } four c zq.four.Sums.ZERO
    let f ← zq.four.Sums.reduce sums
    let i ← c * groups
    let i1 ← i + g
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        zq.four.Four) data i1
    let data1 := index_mut_back f
    ok (cont (iter1, data1))

/-- [glaze_lasting::code::encode_grouped]: loop 3:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.encode_grouped_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (groups : Std.Usize)
  (four : Array zq.four.Four 12#usize) (data : alloc.vec.Vec zq.four.Four)
  (g : Std.Usize) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, data1) => code.encode_grouped_loop1_loop1.body groups four g
      iter1 data1)
    (iter, data)

/-- [glaze_lasting::code::encode_grouped]: loop body 1:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.encode_grouped_loop1.body
  (groups : Std.Usize) (turned : alloc.vec.Vec zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (four : Array zq.four.Four 12#usize)
  (data : alloc.vec.Vec zq.four.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.four.Four
    12#usize) × (alloc.vec.Vec zq.four.Four)) (alloc.vec.Vec zq.four.Four))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some g =>
    let four1 ←
      code.encode_grouped_loop1_loop0
        { start := 0#usize, «end» := params.WIDTH } four turned g
    let data1 ←
      code.encode_grouped_loop1_loop1
        { start := 0#usize, «end» := params.COLUMNS } groups four1 data g
    ok (cont (iter1, four1, data1))

/-- [glaze_lasting::code::encode_grouped]: loop 1:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.encode_grouped_loop1
  (iter : core.ops.range.Range Std.Usize) (groups : Std.Usize)
  (four : Array zq.four.Four 12#usize) (turned : alloc.vec.Vec zq.Zq)
  (data : alloc.vec.Vec zq.four.Four) :
  Result (alloc.vec.Vec zq.four.Four)
  := do
  loop
    (fun (iter1, four1, data1) => code.encode_grouped_loop1.body groups turned
      iter1 four1 data1)
    (iter, four, data)

/-- [glaze_lasting::code::encode_grouped]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.encode_grouped (values : Slice zq.Zq) : Result code.Grouped := do
  let i := Slice.len values
  let rows ← core.num.Usize.div_ceil i params.WIDTH
  let groups ← core.num.Usize.div_ceil rows zq.four.LANES
  let four := Array.repeat 12#usize zq.four.Four.ZERO
  let turned ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone values
  let i1 ← params.COLUMNS * groups
  let data ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO i1
  let i2 := alloc.vec.Vec.len turned
  let i3 ← core.num.Usize.div_ceil i2 2#usize
  let turned1 ←
    code.encode_grouped_loop0 { start := 0#usize, «end» := i3 } turned
  let data1 ←
    code.encode_grouped_loop1 { start := 0#usize, «end» := groups } groups four
      turned1 data
  ok { rows, groups, data := data1 }

/-- [glaze_lasting::code::dots]: loop body 1:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.dots_loop0_loop0.body
  (weights : Slice code.Grouped) (groups : Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array zq.Zq 31#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    zq.Zq 31#usize))) (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let g ← Slice.index_usize weights l
    let i ← c * groups
    let i1 ← c + 1#usize
    let i2 ← i1 * groups
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.four.Four) g.data { start := i, «end» := i2 }
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) column
    let s1 := alloc.vec.Vec.deref v
    let z ← zq.four.dot s s1
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        zq.Zq 31#usize)) out l
    let a1 ← Array.update a c z
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [glaze_lasting::code::dots]: loop 1:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.dots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice code.Grouped)
  (groups : Std.Usize) (out : alloc.vec.Vec (Array zq.Zq 31#usize))
  (column : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four))
  (c : Std.Usize) :
  Result (alloc.vec.Vec (Array zq.Zq 31#usize))
  := do
  loop
    (fun (iter1, out1) => code.dots_loop0_loop0.body weights groups column c
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::code::dots]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.dots_loop0.body
  (weights : Slice code.Grouped) (values : code.Table) (rows : Std.Usize)
  (groups : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array zq.Zq 31#usize))
  (column : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    zq.Zq 31#usize)) × (moulin_core.secret.Secret (alloc.vec.Vec
    zq.four.Four))) (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) values.data
    let i ← c * values.rows
    let i1 ← c * values.rows
    let i2 ← i1 + rows
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v
        { start := i, «end» := i2 }
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.four.Four.Insts.ZeroizeDefaultIsZeroes) column
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s2 ← zq.four.group s s1
    let i3 := Slice.len weights
    let v2 := deref_mut_back1 s2
    let column1 := deref_mut_back v2
    let out1 ←
      code.dots_loop0_loop0 { start := 0#usize, «end» := i3 } weights groups
        out column1 c
    ok (cont (iter1, out1, column1))

/-- [glaze_lasting::code::dots]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.dots_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice code.Grouped)
  (values : code.Table) (rows : Std.Usize) (groups : Std.Usize)
  (out : alloc.vec.Vec (Array zq.Zq 31#usize))
  (column : moulin_core.secret.Secret (alloc.vec.Vec zq.four.Four)) :
  Result (alloc.vec.Vec (Array zq.Zq 31#usize))
  := do
  loop
    (fun (iter1, out1, column1) => code.dots_loop0.body weights values rows
      groups iter1 out1 column1)
    (iter, out, column)

/-- [glaze_lasting::code::dots]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.dots
  (weights : Slice code.Grouped) (values : code.Table) :
  Result (alloc.vec.Vec (Array zq.Zq 31#usize))
  := do
  let g ← Slice.index_usize weights 0#usize
  let g1 ← Slice.index_usize weights 0#usize
  let a := Array.repeat 31#usize zq.Zq.ZERO
  let i := Slice.len weights
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 31#usize
      zq.Zq.Insts.CoreCloneClone) a i
  let v ←
    alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone zq.four.Four.ZERO
      g1.groups
  let column ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.four.Four.Insts.ZeroizeDefaultIsZeroes) v
  code.dots_loop0 { start := 0#usize, «end» := params.COLUMNS } weights values
    g.rows g1.groups out column

/-- [glaze_lasting::code::extend]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.extend_loop.body
  (turned : moulin_core.secret.Secret (Array zq.Zq 23#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 23#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) turned
    let _ ← code.FROM_OPENED
    let i ← params.OPENED
    let i1 ← c - i
    let a1 ← code.FROM_OPENED
    let a2 ← Array.index_usize a1 i1
    let z ← code.weighed a a2
    let a3 ← Array.update out c z
    ok (cont (iter1, a3))

/-- [glaze_lasting::code::extend]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.extend_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize)
  (turned : moulin_core.secret.Secret (Array zq.Zq 23#usize)) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => code.extend_loop.body turned iter1 out1)
    (iter, out)

/-- [glaze_lasting::code::extend]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.extend (first : Slice zq.Zq) : Result (Array zq.Zq 31#usize) := do
  let out := Array.repeat 31#usize zq.Zq.ZERO
  let i ← params.OPENED
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) first { «end» := i }
  let turned ← code.signed 23#usize s
  let i1 ← params.OPENED
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) out { «end» := i1 }
  let i2 ← params.OPENED
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) first { «end» := i2 }
  let s3 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s1 s2
  let i3 ← params.OPENED
  let out1 := index_mut_back s3
  code.extend_loop { start := i3, «end» := params.COLUMNS } out1 turned

/-- [glaze_lasting::code::extend_row]: loop body 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.code.extend_row_loop.body
  (turned : moulin_core.secret.Secret (Array zq.Zq 12#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 12#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) turned
    let _ ← code.FROM_ROW
    let i ← c - params.WIDTH
    let a1 ← code.FROM_ROW
    let a2 ← Array.index_usize a1 i
    let z ← code.weighed a a2
    let a3 ← Array.update out c z
    ok (cont (iter1, a3))

/-- [glaze_lasting::code::extend_row]: loop 0:
    Source: 'glaze/lasting/src/code.rs' -/
@[rust_loop]
def _root_.glaze_lasting.code.extend_row_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize)
  (turned : moulin_core.secret.Secret (Array zq.Zq 12#usize)) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => code.extend_row_loop.body turned iter1 out1)
    (iter, out)

/-- [glaze_lasting::code::extend_row]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.extend_row (first : Slice zq.Zq) : Result (Array zq.Zq 31#usize) := do
  let out := Array.repeat 31#usize zq.Zq.ZERO
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) first { «end» := params.WIDTH }
  let turned ← code.signed 12#usize s
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) out
      { «end» := params.WIDTH }
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) first { «end» := params.WIDTH }
  let s3 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s1 s2
  let out1 := index_mut_back s3
  code.extend_row_loop { start := params.WIDTH, «end» := params.COLUMNS } out1
    turned

/-- [glaze_lasting::code::total]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.total (first : Slice zq.Zq) : Result zq.Zq := do
  let i ← params.OPENED
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) first { «end» := i }
  let s1 ← code.signed 23#usize s
  let a ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 23#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) s1
  let a1 ← code.TOTAL
  code.weighed a a1

/-- [glaze_lasting::code::complete]:
    Source: 'glaze/lasting/src/code.rs' -/
def _root_.glaze_lasting.code.complete
  (first : Slice zq.Zq) (total : zq.Zq) : Result (Array zq.Zq 31#usize) := do
  let a := Array.repeat 23#usize zq.Zq.ZERO
  let values ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 23#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 23#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) values
  let i ← params.FREE
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) a1 { «end» := i }
  let i1 ← params.FREE
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) first { «end» := i1 }
  let s2 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s s1
  let a2 := index_mut_back s2
  let values1 := deref_mut_back a2
  let a3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 23#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) values1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice zq.Zq)) a3 ()
  let z ← code.total s3
  let z1 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub total z
  let a4 ← code.TOTAL
  let i2 ← params.FREE
  let i3 ← Array.index_usize a4 i2
  let z2 ← zq.Zq.from_u64 i3
  let z3 ← zq.Zq.inverse z2
  let z4 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z1 z3
  let (a5, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 23#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) values1
  let i4 ← params.FREE
  let a6 ← Array.update a5 i4 z4
  let values2 := deref_mut_back1 a6
  let a7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 23#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) values2
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice zq.Zq)) a7 ()
  code.extend s4

/-- [glaze_lasting::code::_]
    Source: 'glaze/lasting/src/code.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.code._ : Result Unit := do
  let i ← params.FREE
  let i1 ← params.GAPS
  let i2 ← i + i1
  massert (i2 = params.COLUMNS)
  let a ← code.TOTAL
  let i3 ← params.OPENED
  let i4 ← i3 / 2#usize
  let i5 ← Array.index_usize a i4
  let i6 ← i5 >>> 49#i32
  massert (i6 = 0#u64)

end glaze_lasting
