-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinMajority.Funs.AllocSrcVecMod
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::rounding::ROWS]
    Source: 'moulin/majority/src/rounding.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.rounding.ROWS : Std.Usize := 40#usize

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::sums]: loop body 1:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.sums_loop0_loop0.body
  (v : alloc.vec.Vec Std.U8) (bytes : Std.Usize) (n : Std.Usize)
  (value : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some r =>
    let i ← bytes * r
    let i1 ← n / 8#usize
    let i2 ← i + i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i2
    let i4 ← n % 8#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u8)
    let bit ← lift (UScalar.cast .U64 i6)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) sums
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 r
    let i8 ← lift (core.num.U64.wrapping_sub 0#u64 bit)
    let i9 ← lift (value &&& i8)
    let i10 ← lift (core.num.U64.wrapping_add i7 i9)
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) sums
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v2 r
    let v3 := index_mut_back i10
    let sums1 := deref_mut_back v3
    ok (cont (iter1, sums1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::sums]: loop 1:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (bytes : Std.Usize) (n : Std.Usize) (value : Std.U64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1) => rounding.Audit.sums_loop0_loop0.body v bytes n value
      iter1 sums1)
    (iter, sums)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::sums]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.sums_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (v : alloc.vec.Vec Std.U8) (all : Slice F) (places : Slice Std.Usize)
  (bytes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some n =>
    let i ← n / moulin_core.dist.COORDINATES
    let i1 ← Slice.index_usize places i
    let i2 ← moulin_core.dist.COORDINATES * i1
    let i3 ← n % moulin_core.dist.COORDINATES
    let i4 ← i2 + i3
    let t ← Slice.index_usize all i4
    let value ← moulin_corefieldScalarInst.value t
    let sums1 ←
      rounding.Audit.sums_loop0_loop0
        { start := 0#usize, «end» := rounding.ROWS } v sums bytes n value
    ok (cont (iter1, sums1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::sums]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.sums_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (all : Slice F) (places : Slice Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (bytes : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1) => rounding.Audit.sums_loop0.body
      moulin_corefieldScalarInst v all places bytes iter1 sums1)
    (iter, sums)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::sums]: loop body 2:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.sums_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) sums
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v r
    let t ← moulin_corefieldScalarInst.reduce i
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t
    ok (cont (iter1, out1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::sums]: loop 2:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.sums_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => rounding.Audit.sums_loop1.body
      moulin_corefieldScalarInst sums iter1 out1)
    (iter, out)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::sums]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Audit.sums
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : rounding.Audit) (all : Slice F) (places : Slice Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 rounding.ROWS
  let sums ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let i := alloc.vec.Vec.len self.rows
  let bytes ← i / rounding.ROWS
  let i1 := Slice.len places
  let i2 ← moulin_core.dist.COORDINATES * i1
  let sums1 ←
    rounding.Audit.sums_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i2 } self.rows all places sums bytes
  let v1 := alloc.vec.Vec.with_capacity F rounding.ROWS
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  rounding.Audit.sums_loop1 moulin_corefieldScalarInst
    { start := 0#usize, «end» := rounding.ROWS } sums1 out

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::answer]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.answer_loop0.body
  (v : alloc.vec.Vec Std.Usize) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (shown : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shown)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let i1 ← committee.KEY * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let i3 ← i2 + 1#usize
    let i4 ← committee.KEY * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i1, «end» := i4 }
    let shown1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes shown s
    ok (cont (iter1, shown1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::answer]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.answer_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (seeds : Slice Std.U8)
  (shown : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, shown1) => rounding.Audit.answer_loop0.body v seeds iter1
      shown1)
    (iter, shown)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::answer]: loop body 1:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.answer_loop1.body
  (params : moulin_core.params.Params) (x : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (lifted : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some n =>
    let f ← Slice.index_usize x n
    let i ← n % moulin_core.dist.COORDINATES
    let i1 ← moulin_core.params.Params.lift params i
    let f1 ← moulin_core.field.Fp.reduce i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) lifted
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v n
    let v1 := index_mut_back f2
    let lifted1 := deref_mut_back v1
    ok (cont (iter1, lifted1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::answer]: loop 1:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.answer_loop1
  (iter : core.ops.range.Range Std.Usize) (params : moulin_core.params.Params)
  (x : Slice moulin_core.field.Fp)
  (lifted : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, lifted1) => rounding.Audit.answer_loop1.body params x iter1
      lifted1)
    (iter, lifted)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::answer]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Audit.answer
  (self : rounding.Audit) (ch : channel.Channel)
  (params : moulin_core.params.Params) (seeds : Slice Std.U8)
  (x : Slice moulin_core.field.Fp) (y : Slice moulin_core.field.Fq)
  (p : ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
  (alloc.vec.Vec Std.U8))))) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let (fields, entries) := p
  let shown ← channel.empty
  let sums ← channel.empty
  let v ← group.Group.rounders ch.group
  let s := alloc.vec.Vec.deref v
  let i := alloc.vec.Vec.len self.audited
  let i1 ← committee.KEY * i
  let v1 ← moulin_core.pack.Vector.bytes i1
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
  let f ← wire.Field.plain ch.group wire.Route.Tell s s1
  let fields1 ← alloc.vec.Vec.push fields f
  let s2 := alloc.vec.Vec.deref ch.group.holders
  let v2 ← moulin_core.pack.Vector.values rounding.ROWS
  let v3 ← moulin_core.pack.Vector.values_q rounding.ROWS
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ v2, v3 ]))
  let f1 ← wire.Field.plain ch.group wire.Route.Tell s2 s3
  let fields2 ← alloc.vec.Vec.push fields1 f1
  let b ← core.slice.Slice.is_empty seeds
  let i2 ← if b
           then ok 0#usize
           else ok (alloc.vec.Vec.len self.audited)
  let shown1 ←
    rounding.Audit.answer_loop0 { start := 0#usize, «end» := i2 } self.audited
      seeds shown
  let s4 := alloc.vec.Vec.deref ch.group.holders
  let b1 ← channel.Channel.among ch s4
  if b1
  then
    let i3 := alloc.vec.Vec.len self.audited
    let i4 := alloc.vec.Vec.len self.live
    let i5 ← i3 + i4
    let i6 ← moulin_core.dist.COORDINATES * i5
    let v4 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO i6
    let lifted ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) lifted
    let i7 := alloc.vec.Vec.len v5
    let lifted1 ←
      rounding.Audit.answer_loop1 { start := 0#usize, «end» := i7 } params x
        lifted
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) lifted1
    let s5 := alloc.vec.Vec.deref v6
    let s6 := alloc.vec.Vec.deref self.audited
    let s7 ←
      rounding.Audit.sums moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        self s5 s6
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s7
    let s8 := alloc.vec.Vec.deref v7
    let sums1 ←
      channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s8
    let s9 := alloc.vec.Vec.deref self.audited
    let s10 ←
      rounding.Audit.sums moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        self y s9
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s10
    let s11 := alloc.vec.Vec.deref v8
    let s12 ←
      channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s11
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s12
    let s13 := alloc.vec.Vec.deref v9
    let sums2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes sums1 s13
    let entries1 ← alloc.vec.Vec.push entries shown1
    let entries2 ← alloc.vec.Vec.push entries1 sums2
    ok (fields2, entries2)
  else
    let entries1 ← alloc.vec.Vec.push entries shown1
    let entries2 ← alloc.vec.Vec.push entries1 sums
    ok (fields2, entries2)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Dithers}::stream]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Dithers.stream
  (self : rounding.Dithers) (seed : Slice Std.U8)
  (number : Array Std.U8 2#usize) (c : Std.Usize) (j : Std.U16) :
  Result moulin_core.hash.Stream
  := do
  let s ← lift (Array.to_slice self.session)
  let s1 := alloc.vec.Vec.deref self.salt
  let s2 ← lift (Array.to_slice number)
  let i ← lift (UScalar.cast .U16 c)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s3 ← lift (Array.to_slice a)
  let a1 ← lift (core.num.U16.to_le_bytes j)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  moulin_core.hash.g_under seed suite.DITHER s5

/-- [moulin_majority::rounding::{moulin_majority::rounding::Dithers}::part]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Dithers.part
  (self : rounding.Dithers) (seed : Slice Std.U8)
  (number : Array Std.U8 2#usize) (c : Std.Usize) (part : Std.U16) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← 4#u16 * part
  let a ← rounding.Dithers.stream self seed number c i
  let i1 ← 4#u16 * part
  let i2 ← i1 + 1#u16
  let b ← rounding.Dithers.stream self seed number c i2
  let i3 ← 4#u16 * part
  let i4 ← i3 + 2#u16
  let d ← rounding.Dithers.stream self seed number c i4
  let i5 ← 4#u16 * part
  let i6 ← i5 + 3#u16
  let e ← rounding.Dithers.stream self seed number c i6
  let i7 ← lift (UScalar.cast .Usize part)
  let g ← Array.index_usize self.widths i7
  let i8 ←
    if part = 0#u16
    then moulin_core.fips.LEN_L
    else moulin_core.fips.LEN_K
  moulin_core.gauss.sample (Array.make 4#usize [ a, b, d, e ]) g i8

/-- [moulin_majority::rounding::{moulin_majority::rounding::Dithers}::of]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Dithers.of
  (self : rounding.Dithers) (seed : Slice Std.U8)
  (number : Array Std.U8 2#usize) (c : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let both ← rounding.Dithers.part self seed number c 0#u16
  let s ← rounding.Dithers.part self seed number c 1#u16
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  moulin_core.secret.SecretVec.extend_from_slice
    I64.Insts.ZeroizeDefaultIsZeroes both s1

/-- [moulin_majority::rounding::less]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.less_loop.body
  (rounded : Slice moulin_core.field.Fq) (weight : moulin_core.field.Fq)
  (mask : Slice moulin_core.field.Fq) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let f ← Slice.index_usize rounded g
    let f1 ← Slice.index_usize mask g
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithMulFqFq.mul weight f1
    let f3 ← moulin_core.field.Fq.Insts.CoreOpsArithSubFqFq.sub f f2
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes out f3
    ok (cont (iter1, out1))

/-- [moulin_majority::rounding::less]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.less_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (rounded : Slice moulin_core.field.Fq) (weight : moulin_core.field.Fq)
  (mask : Slice moulin_core.field.Fq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, out1) => rounding.less_loop.body rounded weight mask iter1
      out1)
    (iter, out)

/-- [moulin_majority::rounding::less]:
    Source: 'moulin/majority/src/rounding.rs' -/
@[reducible]
def _root_.moulin_majority.rounding.less
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (rounded : Slice moulin_core.field.Fq) (weight : moulin_core.field.Fq)
  (mask : Slice moulin_core.field.Fq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  rounding.less_loop
    { start := 0#usize, «end» := moulin_core.dist.COORDINATES } out rounded
    weight mask

/-- [moulin_majority::rounding::additive]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.additive_loop.body
  (weight : moulin_core.field.Fp) (x : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (share : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some k =>
    let f ← Slice.index_usize x k
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let v1 := index_mut_back f1
    let share1 := deref_mut_back v1
    ok (cont (iter1, share1))

/-- [moulin_majority::rounding::additive]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.additive_loop
  (iter : core.ops.range.Range Std.Usize) (weight : moulin_core.field.Fp)
  (x : Slice moulin_core.field.Fp)
  (share : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, share1) => rounding.additive_loop.body weight x iter1 share1)
    (iter, share)

/-- [moulin_majority::rounding::additive]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.additive
  (ch : channel.Channel) (rounders : Slice Std.Usize)
  (weight : moulin_core.field.Fp) (x : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len x
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let share ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len x
  let share1 ←
    rounding.additive_loop { start := 0#usize, «end» := i1 } weight x share
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ←
    channel.Channel.pad moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch
      suite.ROUND_PAD 0#usize rounders s
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

/-- [moulin_majority::rounding::rounded]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.rounded_loop.body
  (params : moulin_core.params.Params) (x : Slice moulin_core.field.Fp)
  (dithers : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some g =>
    let f ← Slice.index_usize x g
    let i ← moulin_core.params.Params.lift params g
    let f1 ← moulin_core.field.Fp.reduce i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i1 ← Slice.index_usize dithers g
    let i2 ← lift (IScalar.cast .I128 i1)
    let f3 ← moulin_core.lift.round_to_q f2 i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v g
    let v1 := index_mut_back f3
    let y1 := deref_mut_back v1
    ok (cont (iter1, y1))

/-- [moulin_majority::rounding::rounded]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.rounded_loop
  (iter : core.ops.range.Range Std.Usize) (params : moulin_core.params.Params)
  (x : Slice moulin_core.field.Fp) (dithers : Slice Std.I64)
  (y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, y1) => rounding.rounded_loop.body params x dithers iter1 y1)
    (iter, y)

/-- [moulin_majority::rounding::rounded]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.rounded
  (params : moulin_core.params.Params) (x : Slice moulin_core.field.Fp)
  (dithers : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let v ←
    alloc.vec.from_elem moulin_core.field.Fq.Insts.CoreCloneClone
      moulin_core.field.Fq.ZERO moulin_core.dist.COORDINATES
  let y ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v
  rounding.rounded_loop
    { start := 0#usize, «end» := moulin_core.dist.COORDINATES } params x
    dithers y

/-- [moulin_majority::rounding::{moulin_majority::rounding::Dithers}::round]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Dithers.round_loop.body
  (self : rounding.Dithers) (g : group.Group) (i : Std.Usize)
  (params : moulin_core.params.Params) (seeds : Slice Std.U8)
  (y : Slice moulin_core.field.Fq) (weight_q : moulin_core.field.Fq)
  (share : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← committee.KEY * c
    let i2 ← c + 1#usize
    let i3 ← committee.KEY * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i1, «end» := i3 }
    let a ← group.Group.number g i
    let dithers ← rounding.Dithers.of self s a c
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share
    let i4 ← moulin_core.dist.COORDINATES * c
    let i5 ← c + 1#usize
    let i6 ← moulin_core.dist.COORDINATES * i5
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v { start := i4, «end» := i6 }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) dithers
    let s2 := alloc.vec.Vec.deref v1
    let rounded ← rounding.rounded params s1 s2
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) rounded
    let s3 := alloc.vec.Vec.deref v2
    let i7 ← moulin_core.dist.COORDINATES * c
    let i8 ← c + 1#usize
    let i9 ← moulin_core.dist.COORDINATES * i8
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) y { start := i7, «end» := i9 }
    let out1 ← rounding.less out s3 weight_q s4
    ok (cont (iter1, out1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Dithers}::round]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Dithers.round_loop
  (iter : core.ops.range.Range Std.Usize) (self : rounding.Dithers)
  (g : group.Group) (i : Std.Usize) (params : moulin_core.params.Params)
  (seeds : Slice Std.U8) (y : Slice moulin_core.field.Fq)
  (weight_q : moulin_core.field.Fq)
  (share : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, out1) => rounding.Dithers.round_loop.body self g i params
      seeds y weight_q share iter1 out1)
    (iter, out)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Dithers}::round]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Dithers.round
  (self : rounding.Dithers) (ch : channel.Channel)
  (params : moulin_core.params.Params) (seeds : Slice Std.U8)
  (x : Slice moulin_core.field.Fp) (y : Slice moulin_core.field.Fq)
  (count : Std.Usize) :
  Result (wire.Field × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let rounders ← group.Group.rounders ch.group
  let s := alloc.vec.Vec.deref rounders
  let i ← moulin_core.dist.COORDINATES * count
  let v ← moulin_core.pack.Vector.values_q i
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let field ← wire.Field.plain ch.group wire.Route.Tell s s1
  let s2 := alloc.vec.Vec.deref rounders
  let b ← channel.Channel.among ch s2
  if b
  then
    let s3 := alloc.vec.Vec.deref rounders
    let weight ←
      group.Group.weight moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        ch.group s3 ch.me
    let s4 := alloc.vec.Vec.deref rounders
    let weight_q ←
      group.Group.weight moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        ch.group s4 ch.me
    let s5 := alloc.vec.Vec.deref rounders
    let i1 ← moulin_core.dist.COORDINATES * count
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.Fp) x
        { «end» := i1 }
    let share ← rounding.additive ch s5 weight s6
    let out ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fq)
    let out1 ←
      rounding.Dithers.round_loop { start := 0#usize, «end» := count } self
        ch.group ch.me params seeds y weight_q share out
    let s7 := alloc.vec.Vec.deref rounders
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) out1
    let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s9 ←
      channel.Channel.pad moulin_core.field.Fq.Insts.Moulin_coreFieldScalar ch
        suite.FIELD_PAD 0#usize s7 s8
    let v2 := deref_mut_back1 s9
    let out2 := deref_mut_back v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) out2
    let s10 := alloc.vec.Vec.deref v3
    let s11 ←
      channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s10
    ok (field, s11)
  else let s3 ← channel.empty
       ok (field, s3)

/-- [moulin_majority::rounding::candidates]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.candidates (task : committee.Task) : Result Std.Usize := do
  task.attempts + task.audits

/-- [moulin_majority::rounding::{impl core::default::Default for moulin_majority::rounding::Audit}::default]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Audit.Insts.CoreDefaultDefault.default
  : Result rounding.Audit := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.Usize
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.Usize
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  ok { audited := v, live := v1, rows := v2 }

/-- [moulin_majority::rounding::{moulin_majority::rounding::Dithers}::new]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Dithers.new
  (task : committee.Task) (session : Array Std.U8 64#usize) :
  Result rounding.Dithers
  := do
  let g ← Array.index_usize task.params.dithers 0#usize
  let g1 ← moulin_core.gauss.widths.honest_majority_share g task.group.f
  let g2 ← Array.index_usize task.params.dithers 1#usize
  let g3 ← moulin_core.gauss.widths.honest_majority_share g2 task.group.f
  ok
    {
      session,
      salt := (alloc.vec.Vec.new Std.U8),
      widths := (Array.make 2#usize [ g1, g3 ])
    }

/-- [moulin_majority::rounding::seed_commitment]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.seed_commitment
  (seed : Slice Std.U8) (nonce : Slice Std.U8) (number : Array Std.U8 2#usize)
  (c : Std.Usize) :
  Result (Array Std.U8 192#usize)
  := do
  let s ← lift (Array.to_slice number)
  let i ← lift (UScalar.cast .U16 c)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ nonce, s, s1 ]))
  let s3 ← moulin_core.hash.g_under seed suite.SEED s2
  let (a1, _) ← moulin_core.hash.Stream.bytes 192#usize s3
  ok a1

/-- [moulin_majority::rounding::joined]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.joined
  (x : moulin_core.field.Fp) (y : moulin_core.field.Fq) : Result Std.U128 := do
  let i ← moulin_core.field.P
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← lift (UScalar.cast .U128 moulin_core.field.Q)
  let whole ← i1 * i2
  let i3 ← moulin_core.field.Fp.value x
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← moulin_core.field.P
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← moulin_core.field.Fp.value x
  let f ← moulin_core.field.Fq.reduce i7
  let f1 ← moulin_core.field.Fq.Insts.CoreOpsArithSubFqFq.sub y f
  let i8 ← moulin_core.field.Fq.value f1
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← i6 * i9
  let sum ← i4 + i10
  let i11 ← whole / 2#u128
  if sum > i11
  then whole - sum
  else ok sum

/-- [moulin_majority::rounding::within]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.within (left : Std.U128) (terms : Std.Usize) : Result Bool := do
  let i ← moulin_core.field.P
  let p ← lift (UScalar.cast .U128 i)
  let a ← left / p
  let b ← left % p
  let i1 ← lift (UScalar.cast .U128 terms)
  let room ← 8027#u128 * i1
  let i2 ← 500#u128 * a
  let used ← i2 * a
  if used > room
  then ok false
  else
    let i3 ← room - used
    let i4 ← 1#u128 <<< 34#i32
    let rest ← if i3 < i4
               then room - used
               else 1#u128 <<< 34#i32
    let i5 ← 500#u128 * b
    let i6 ← 2#u128 * a
    let i7 ← i6 * p
    let i8 ← i7 + b
    let i9 ← i5 * i8
    let i10 ← rest * p
    let i11 ← i10 * p
    ok (i9 <= i11)

/-- [moulin_majority::rounding::subset_sums]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.subset_sums_loop.body
  (v : alloc.vec.Vec Std.Usize) (told : Slice wire.Cut) (middle : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec moulin_core.field.Fp)
  (b : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fq))
    ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some h =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v h
    let c ← Slice.index_usize told i
    let s ← wire.Cut.at c 4#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := middle }
    let a1 ←
      moulin_core.pack.read_into
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1 a
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v h
    let c1 ← Slice.index_usize told i1
    let s2 ← wire.Cut.at c1 4#usize
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s2
        { start := middle }
    let b1 ←
      moulin_core.pack.read_into
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3 b
    ok (cont (iter1, a1, b1))

/-- [moulin_majority::rounding::subset_sums]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.subset_sums_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (told : Slice wire.Cut) (a : alloc.vec.Vec moulin_core.field.Fp)
  (b : alloc.vec.Vec moulin_core.field.Fq) (middle : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, a1, b1) => rounding.subset_sums_loop.body v told middle iter1
      a1 b1)
    (iter, a, b)

/-- [moulin_majority::rounding::subset_sums]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.subset_sums
  (group1 : group.Group) (told : Slice wire.Cut) :
  Result (Option ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  let v ← moulin_core.pack.Vector.values rounding.ROWS
  let middle ← moulin_core.pack.Vector.len v
  let i := alloc.vec.Vec.len group1.holders
  let (a, b) ←
    rounding.subset_sums_loop { start := 0#usize, «end» := i } group1.holders
      told (alloc.vec.Vec.new moulin_core.field.Fp) (alloc.vec.Vec.new
      moulin_core.field.Fq) middle
  let s := alloc.vec.Vec.deref group1.holders
  let points ← group.Group.points group1 s
  let s1 := alloc.vec.Vec.deref points
  let f ←
    moulin_core.shamir.Fit.at_zero
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1 group1.f
  let s2 := alloc.vec.Vec.deref a
  let o ←
    moulin_core.shamir.Fit.open
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f s2
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s3 := alloc.vec.Vec.deref points
    let f1 ←
      moulin_core.shamir.Fit.at_zero
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3 group1.f
    let s4 := alloc.vec.Vec.deref b
    let o1 ←
      moulin_core.shamir.Fit.open
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar f1 s4
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => ok (some (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
        moulin_core.field.Fq)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
      moulin_core.field.Fq)) residual

/-- [moulin_majority::rounding::add_small]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.add_small_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (small : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (values : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some g =>
    let t ← Slice.index_usize values g
    let i ← Slice.index_usize small g
    let t1 ← moulin_corefieldScalarInst.small i
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let s ← Slice.update values g t2
    ok (cont (iter1, s))

/-- [moulin_majority::rounding::add_small]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.add_small_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (small : Slice Std.I64) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, values1) => rounding.add_small_loop.body
      moulin_corefieldScalarInst small iter1 values1)
    (iter, values)

/-- [moulin_majority::rounding::add_small]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.add_small
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (small : Slice Std.I64) :
  Result (Slice F)
  := do
  let i := Slice.len values
  rounding.add_small_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } values small

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::dithers]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.dithers_loop.body
  (v : alloc.vec.Vec Std.Usize) (group1 : group.Group)
  (dithers : rounding.Dithers) (told : Slice wire.Cut)
  (rounders : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (d : alloc.vec.Vec moulin_core.field.Fp)
  (d_q : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fq))
    ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, d_q))
  | some r =>
    let i := alloc.vec.Vec.len v
    let i1 ← r / i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        rounders i1
    let i3 := alloc.vec.Vec.len v
    let k ← r % i3
    let c ← Slice.index_usize told i2
    let s ← wire.Cut.at c 2#usize
    let i4 ← committee.KEY * k
    let i5 ← k + 1#usize
    let i6 ← committee.KEY * i5
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s { start := i4, «end» := i6 }
    let a ← group.Group.number group1 i2
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let own ← rounding.Dithers.of dithers s1 a i7
    let i8 ← moulin_core.dist.COORDINATES * k
    let i9 ← k + 1#usize
    let i10 ← moulin_core.dist.COORDINATES * i9
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) d { start := i8, «end» := i10 }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) own
    let s3 := alloc.vec.Vec.deref v1
    let s4 ←
      rounding.add_small moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
        s3
    let i11 ← moulin_core.dist.COORDINATES * k
    let i12 ← k + 1#usize
    let i13 ← moulin_core.dist.COORDINATES * i12
    let (s5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) d_q { start := i11, «end» := i13 }
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) own
    let s6 := alloc.vec.Vec.deref v2
    let s7 ←
      rounding.add_small moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s5
        s6
    let d_q1 := index_mut_back1 s7
    let d1 := index_mut_back s4
    ok (cont (iter1, d1, d_q1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::dithers]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.dithers_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (group1 : group.Group) (dithers : rounding.Dithers) (told : Slice wire.Cut)
  (rounders : alloc.vec.Vec Std.Usize) (d : alloc.vec.Vec moulin_core.field.Fp)
  (d_q : alloc.vec.Vec moulin_core.field.Fq) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, d1, d_q1) => rounding.Audit.dithers_loop.body v group1 dithers
      told rounders iter1 d1 d_q1)
    (iter, d, d_q)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::dithers]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Audit.dithers
  (self : rounding.Audit) (group1 : group.Group) (dithers : rounding.Dithers)
  (told : Slice wire.Cut) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq))
  := do
  let rounders ← group.Group.rounders group1
  let i := alloc.vec.Vec.len self.audited
  let count ← moulin_core.dist.COORDINATES * i
  let d ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO count
  let d_q ←
    alloc.vec.from_elem moulin_core.field.Fq.Insts.CoreCloneClone
      moulin_core.field.Fq.ZERO count
  let i1 := alloc.vec.Vec.len rounders
  let i2 := alloc.vec.Vec.len self.audited
  let i3 ← i1 * i2
  rounding.Audit.dithers_loop { start := 0#usize, «end» := i3 } self.audited
    group1 dithers told rounders d d_q

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::passes]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.passes_loop.body
  (rounders : alloc.vec.Vec Std.Usize) (count : Std.Usize)
  (a : alloc.vec.Vec moulin_core.field.Fp)
  (b : alloc.vec.Vec moulin_core.field.Fq)
  (d : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (d_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (opened : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize) (small : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some r =>
    let i ← lift (UScalar.hcast .I64 moulin_core.field.Q)
    let f ← moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.small i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) a r
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f2
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) d
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v r
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f4
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) opened
    let f6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v1 r
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) b r
    let f8 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f6 f7
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) d_q
    let f9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v2 r
    let f10 ← moulin_core.field.Fq.Insts.CoreOpsArithSubFqFq.sub f8 f9
    let left ← rounding.joined f5 f10
    if small
    then
      let i1 := alloc.vec.Vec.len rounders
      let i2 ← count * i1
      let small1 ← rounding.within left i2
      ok (cont (iter1, small1))
    else ok (cont (iter1, false))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::passes]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.passes_loop
  (iter : core.ops.range.Range Std.Usize) (rounders : alloc.vec.Vec Std.Usize)
  (count : Std.Usize) (a : alloc.vec.Vec moulin_core.field.Fp)
  (b : alloc.vec.Vec moulin_core.field.Fq)
  (d : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (d_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (opened : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (small : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, small1) => rounding.Audit.passes_loop.body rounders count a b
      d d_q opened iter1 small1)
    (iter, small)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::passes]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Audit.passes
  (self : rounding.Audit) (group1 : group.Group) (dithers : rounding.Dithers)
  (opened : Slice moulin_core.field.Fq) (told : Slice wire.Cut) :
  Result Bool
  := do
  let rounders ← group.Group.rounders group1
  let i := alloc.vec.Vec.len self.audited
  let count ← moulin_core.dist.COORDINATES * i
  let o ← rounding.subset_sums group1 told
  match o with
  | none => ok false
  | some p =>
    let (a, b) := p
    let (d, d_q) ← rounding.Audit.dithers self group1 dithers told
    let i1 := alloc.vec.Vec.len self.audited
    let places ← group.span 0#usize i1
    let s := alloc.vec.Vec.deref d
    let s1 := alloc.vec.Vec.deref places
    let d1 ←
      rounding.Audit.sums moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        self s s1
    let s2 := alloc.vec.Vec.deref d_q
    let s3 := alloc.vec.Vec.deref places
    let d_q1 ←
      rounding.Audit.sums moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        self s2 s3
    let s4 := alloc.vec.Vec.deref self.audited
    let opened1 ←
      rounding.Audit.sums moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
        self opened s4
    rounding.Audit.passes_loop { start := 0#usize, «end» := rounding.ROWS }
      rounders count a b d1 d_q1 opened1 true

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::false_seeds]: loop body 1:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.false_seeds_loop0_loop0.body
  (v : alloc.vec.Vec Std.Usize) (group1 : group.Group)
  (nonces : Slice (alloc.vec.Vec Std.U8))
  (commitments : Slice (alloc.vec.Vec Std.U8)) (told : Slice wire.Cut)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (bound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bound)
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let c1 ← Slice.index_usize told i
    let s ← wire.Cut.at c1 2#usize
    let i1 ← committee.KEY * k
    let i2 ← k + 1#usize
    let i3 ← committee.KEY * i2
    let seed ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s { start := i1, «end» := i3 }
    let v1 ← Slice.index_usize commitments i
    let i4 ← channel.COMMITMENT * c
    let i5 ← c + 1#usize
    let i6 ← channel.COMMITMENT * i5
    let due ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i4, «end» := i6 }
    if bound
    then
      let v2 ← Slice.index_usize nonces i
      let s1 := alloc.vec.Vec.deref v2
      let a ← group.Group.number group1 i
      let a1 ← rounding.seed_commitment seed s1 a c
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let bound1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 due
      ok (cont (iter1, bound1))
    else ok (cont (iter1, false))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::false_seeds]: loop 1:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.false_seeds_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (group1 : group.Group) (nonces : Slice (alloc.vec.Vec Std.U8))
  (commitments : Slice (alloc.vec.Vec Std.U8)) (told : Slice wire.Cut)
  (i : Std.Usize) (bound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, bound1) => rounding.Audit.false_seeds_loop0_loop0.body v
      group1 nonces commitments told i iter1 bound1)
    (iter, bound)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::false_seeds]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.false_seeds_loop0.body
  (self : rounding.Audit) (group1 : group.Group)
  (nonces : Slice (alloc.vec.Vec Std.U8))
  (commitments : Slice (alloc.vec.Vec Std.U8)) (told : Slice wire.Cut)
  (rounders : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (named : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done named)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        rounders r
    let i1 := alloc.vec.Vec.len self.audited
    let bound ←
      rounding.Audit.false_seeds_loop0_loop0 { start := 0#usize, «end» := i1 }
        self.audited group1 nonces commitments told i true
    if bound
    then ok (cont (iter1, named))
    else let named1 ← alloc.vec.Vec.push named i
         ok (cont (iter1, named1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::false_seeds]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.false_seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (self : rounding.Audit)
  (group1 : group.Group) (nonces : Slice (alloc.vec.Vec Std.U8))
  (commitments : Slice (alloc.vec.Vec Std.U8)) (told : Slice wire.Cut)
  (rounders : alloc.vec.Vec Std.Usize) (named : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, named1) => rounding.Audit.false_seeds_loop0.body self group1
      nonces commitments told rounders iter1 named1)
    (iter, named)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::false_seeds]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Audit.false_seeds
  (self : rounding.Audit) (group1 : group.Group)
  (nonces : Slice (alloc.vec.Vec Std.U8))
  (commitments : Slice (alloc.vec.Vec Std.U8)) (told : Slice wire.Cut) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let rounders ← group.Group.rounders group1
  let i := alloc.vec.Vec.len rounders
  rounding.Audit.false_seeds_loop0 { start := 0#usize, «end» := i } self group1
    nonces commitments told rounders (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::rounding::place]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.place
  (stream : moulin_core.hash.Stream) (left : Std.Usize) (all : Std.Usize) :
  Result (Std.Usize × moulin_core.hash.Stream)
  := do
  let i ← lift (core.num.Usize.leading_zeros left)
  let bits ← core.num.Usize.BITS - i
  if all < 256#usize
  then
    let i1 ← lift (UScalar.cast .U64 left)
    let (i2, stream1) ← moulin_core.hash.Stream.draw 1#usize stream i1 bits
    let i3 ← lift (UScalar.cast .Usize i2)
    ok (i3, stream1)
  else
    let i1 ← lift (UScalar.cast .U64 left)
    let (i2, stream1) ← moulin_core.hash.Stream.draw 2#usize stream i1 bits
    let i3 ← lift (UScalar.cast .Usize i2)
    ok (i3, stream1)

/-- [moulin_majority::rounding::unaudited]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.unaudited_loop.body
  (all : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : moulin_core.hash.Stream) (live : alloc.vec.Vec Std.Usize)
  (served : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.hash.Stream × (alloc.vec.Vec Std.Usize) × Bool)
    (moulin_core.hash.Stream × (alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, live, served))
  | some _ =>
    let i := alloc.vec.Vec.len live
    let (x, stream1) ← rounding.place stream i all
    let i1 := alloc.vec.Vec.len live
    if x < i1
    then
      let s := alloc.vec.Vec.deref live
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          live x
      let live1 ← group.without s i2
      ok (cont (iter1, stream1, live1, served))
    else ok (cont (iter1, stream1, live, false))

/-- [moulin_majority::rounding::unaudited]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.unaudited_loop
  (iter : core.ops.range.Range Std.Usize) (stream : moulin_core.hash.Stream)
  (all : Std.Usize) (live : alloc.vec.Vec Std.Usize) (served : Bool) :
  Result (moulin_core.hash.Stream × (alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, stream1, live1, served1) => rounding.unaudited_loop.body all
      iter1 stream1 live1 served1)
    (iter, stream, live, served)

/-- [moulin_majority::rounding::unaudited]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.unaudited
  (stream : moulin_core.hash.Stream) (all : Std.Usize) (audits : Std.Usize) :
  Result ((Option (alloc.vec.Vec Std.Usize)) × moulin_core.hash.Stream)
  := do
  let live ← group.span 0#usize all
  let (stream1, live1, served) ←
    rounding.unaudited_loop { start := 0#usize, «end» := audits } stream all
      live true
  if served
  then ok (some live1, stream1)
  else ok (none, stream1)

/-- [moulin_majority::rounding::audit_stream]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.audit_stream
  (session : Array Std.U8 64#usize) (string : Slice Std.U8) :
  Result moulin_core.hash.Stream
  := do
  let s ← lift (Array.to_slice session)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, string ]))
  moulin_core.hash.g suite.AUDIT s1

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::draw]: loop body 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.rounding.Audit.draw_loop.body
  (live : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (audited : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done audited)
  | some c =>
    let s := alloc.vec.Vec.deref live
    let b ← group.has s c
    if b
    then ok (cont (iter1, audited))
    else
      let audited1 ← alloc.vec.Vec.push audited c
      ok (cont (iter1, audited1))

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::draw]: loop 0:
    Source: 'moulin/majority/src/rounding.rs' -/
@[rust_loop]
def _root_.moulin_majority.rounding.Audit.draw_loop
  (iter : core.ops.range.Range Std.Usize) (live : alloc.vec.Vec Std.Usize)
  (audited : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, audited1) => rounding.Audit.draw_loop.body live iter1
      audited1)
    (iter, audited)

/-- [moulin_majority::rounding::{moulin_majority::rounding::Audit}::draw]:
    Source: 'moulin/majority/src/rounding.rs' -/
def _root_.moulin_majority.rounding.Audit.draw
  (task : committee.Task) (session : Array Std.U8 64#usize)
  (string : Slice Std.U8) :
  Result (Option rounding.Audit)
  := do
  let stream ← rounding.audit_stream session string
  let all ← rounding.candidates task
  let (o, stream1) ← rounding.unaudited stream all task.audits
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← rounding.ROWS * moulin_core.dist.COORDINATES
    let i1 ← i / 8#usize
    let i2 ← i1 * task.audits
    let rows ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let audited ←
      rounding.Audit.draw_loop { start := 0#usize, «end» := all } val
        (alloc.vec.Vec.new Std.Usize)
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let (_, s1) ← moulin_core.hash.Stream.fill stream1 s
    let rows1 := deref_mut_back s1
    ok (some { audited, live := val, rows := rows1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      rounding.Audit residual

/-- Trait implementation: [moulin_majority::rounding::{impl core::default::Default for moulin_majority::rounding::Audit}]
    Source: 'moulin/majority/src/rounding.rs' -/
@[reducible]
def _root_.moulin_majority.rounding.Audit.Insts.CoreDefaultDefault : core.default.Default
  rounding.Audit := {
  default := rounding.Audit.Insts.CoreDefaultDefault.default
}

end moulin_majority
