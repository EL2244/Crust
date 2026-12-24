-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoordinatorRelay
import Rust.MoulinMajorityFull.Funs.CoreSrcSliceCmp
import Rust.MoulinMajorityFull.Funs.Dist
import Rust.MoulinMajorityFull.Funs.EngineGauss
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Lift
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Params
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Audit
import Rust.MoulinMajorityFull.Types.CoordinatorRelay
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.Params
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::audit::ROWS]
    Source: 'moulin/majority-full/src/audit.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.audit.ROWS : Std.Usize := 40#usize

/-- [moulin_majority_full::audit::seed_hash]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.seed_hash
  (seed : Slice Std.U8) (nonce : Slice Std.U8) (party : Std.U16)
  (c : Std.Usize) :
  Result (Array Std.U8 192#usize)
  := do
  let a ← lift (core.num.U16.to_le_bytes party)
  let s ← lift (Array.to_slice a)
  let i ← lift (UScalar.cast .U16 c)
  let a1 ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a1)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ nonce, s, s1 ]))
  let s3 ← hash.g_under seed (Rust.toStr "seed") s2
  let (a2, _) ← hash.Stream.bytes 192#usize s3
  ok a2

/-- [moulin_majority_full::audit::is_rounder]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.is_rounder
  (quorum1 : quorum.Quorum) (place : Std.Usize) : Result Bool := do
  let r ← quorum.Quorum.places quorum1 quorum.Side.Rounders
  ok (place < r.end)

/-- [moulin_majority_full::audit::audits]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.audits
  (kind : task.Kind) (attempts : Std.Usize) : Result Std.Usize := do
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq kind task.Kind.Packed
  if b
  then
    let i ← attempts / 4#usize
    if i > 4#usize
    then attempts / 4#usize
    else ok 4#usize
  else ok attempts

/-- [moulin_majority_full::audit::candidates]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.candidates
  (kind : task.Kind) (attempts : Std.Usize) : Result Std.Usize := do
  let i ← audit.audits kind attempts
  attempts + i

/-- [moulin_majority_full::audit::seeds_of]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.seeds_of
  (quorum1 : quorum.Quorum) (place : Std.Usize) (attempts : Std.Usize) :
  Result Std.Usize
  := do
  let b ← audit.is_rounder quorum1 place
  if b
  then audit.candidates quorum1.kind attempts
  else ok 0#usize

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::of]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Rounding.of
  (params1 : params.Params) (quorum1 : quorum.Quorum)
  (rid : Array Std.U8 64#usize) (first_salt : Array Std.U8 64#usize) :
  Result audit.Rounding
  := do
  ok { params := params1, f := quorum1.f, rid, first_salt }

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::stream]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Rounding.stream
  (self : audit.Rounding) (seed : Slice Std.U8) (party : Std.U16)
  (c : Std.Usize) (j : Std.U16) :
  Result hash.Stream
  := do
  let party1 ← lift (core.num.U16.to_le_bytes party)
  let i ← lift (UScalar.cast .U16 c)
  let number ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice self.rid)
  let s1 ← lift (Array.to_slice self.first_salt)
  let s2 ← lift (Array.to_slice party1)
  let s3 ← lift (Array.to_slice number)
  let a ← lift (core.num.U16.to_le_bytes j)
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  hash.g_under seed (Rust.toStr "dither") s5

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::part]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Rounding.part
  (self : audit.Rounding) (seed : Slice Std.U8) (party : Std.U16)
  (c : Std.Usize) (part : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← lift (UScalar.cast .U16 part)
  let i1 ← i - 1#u16
  let first ← 4#u16 * i1
  let s ← audit.Rounding.stream self seed party c first
  let i2 ← first + 1#u16
  let s1 ← audit.Rounding.stream self seed party c i2
  let i3 ← first + 2#u16
  let s2 ← audit.Rounding.stream self seed party c i3
  let i4 ← first + 3#u16
  let s3 ← audit.Rounding.stream self seed party c i4
  engine.gauss.dither (Array.make 4#usize [ s, s1, s2, s3 ]) self.f part

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::dithers]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Rounding.dithers
  (self : audit.Rounding) (seed : Slice Std.U8) (party : Std.U16)
  (c : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let both ← audit.Rounding.part self seed party c 1#usize
  let s ← audit.Rounding.part self seed party c 2#usize
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  secret.SecretVec.extend_from_slice I64.Insts.ZeroizeDefaultIsZeroes both s1

/-- [moulin_majority_full::audit::rounded]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.rounded_loop.body
  (params1 : params.Params) (x : Slice field.Fp) (dithers : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (y : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some g =>
    let f ← Slice.index_usize x g
    let i ← params.Params.lift params1 g
    let f1 ← field.Fp.reduce i
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let i1 ← Slice.index_usize dithers g
    let i2 ← lift (IScalar.cast .I128 i1)
    let f3 ← lift.round_to_q f2 i2
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) y
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fq)
        v g
    let v1 := index_mut_back f3
    let y1 := deref_mut_back v1
    ok (cont (iter1, y1))

/-- [moulin_majority_full::audit::rounded]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.rounded_loop
  (iter : core.ops.range.Range Std.Usize) (params1 : params.Params)
  (x : Slice field.Fp) (dithers : Slice Std.I64)
  (y : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, y1) => audit.rounded_loop.body params1 x dithers iter1 y1)
    (iter, y)

/-- [moulin_majority_full::audit::rounded]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.rounded
  (params1 : params.Params) (x : Slice field.Fp) (dithers : Slice Std.I64) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  let i := Slice.len x
  massert (i = dist.COORDINATES)
  let i1 := Slice.len dithers
  massert (i1 = dist.COORDINATES)
  let v ←
    alloc.vec.from_elem field.Fq.Insts.CoreCloneClone field.Fq.ZERO
      dist.COORDINATES
  let y ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v
  audit.rounded_loop { start := 0#usize, «end» := dist.COORDINATES } params1 x
    dithers y

/-- [moulin_majority_full::audit::less]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.less_loop.body
  (y : Slice field.Fq) (weight : field.Fq) (mq : Slice field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (field1 : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done field1)
  | some g =>
    let f ← Slice.index_usize y g
    let f1 ← Slice.index_usize mq g
    let f2 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul weight f1
    let f3 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f f2
    let field2 ←
      secret.SecretVec.push field.Fq.Insts.ZeroizeDefaultIsZeroes field1 f3
    ok (cont (iter1, field2))

/-- [moulin_majority_full::audit::less]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.less_loop
  (iter : core.ops.range.Range Std.Usize)
  (field1 : secret.Secret (alloc.vec.Vec field.Fq)) (y : Slice field.Fq)
  (weight : field.Fq) (mq : Slice field.Fq) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, field2) => audit.less_loop.body y weight mq iter1 field2)
    (iter, field1)

/-- [moulin_majority_full::audit::less]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.less
  (field1 : secret.Secret (alloc.vec.Vec field.Fq)) (y : Slice field.Fq)
  (weight : field.Fq) (mq : Slice field.Fq) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  let i := Slice.len y
  audit.less_loop { start := 0#usize, «end» := i } field1 y weight mq

/-- [moulin_majority_full::audit::candidate]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.candidate
  {T : Type} (all : Slice T) (c : Std.Usize) : Result (Slice T) := do
  let i ← dist.COORDINATES * c
  let i1 ← c + 1#usize
  let i2 ← dist.COORDINATES * i1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
    all { start := i, «end» := i2 }

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::field]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Rounding.field_loop0.body
  (cx : Slice field.Fp) (weight : field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let f ← Slice.index_usize cx k
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v k
    let v1 := index_mut_back f1
    let x1 := deref_mut_back v1
    ok (cont (iter1, x1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::field]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Rounding.field_loop0
  (iter : core.ops.range.Range Std.Usize) (cx : Slice field.Fp)
  (weight : field.Fp) (x : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, x1) => audit.Rounding.field_loop0.body cx weight iter1 x1)
    (iter, x)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::field]: loop body 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Rounding.field_loop1.body
  (link1 : link.Link) (self : audit.Rounding) (l : link.line.Line)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals)) (mq : Slice field.Fq)
  (quorum1 : quorum.Quorum) (weight_q : field.Fq)
  (x : secret.Secret (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (field1 : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fq))) (secret.Secret (alloc.vec.Vec field.Fq)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done field1)
  | some c =>
    let s2 ←
      link.Link.seed
        {
          line := l,
          quorum := a,
          place := i,
          keys := a1,
          rid := a2,
          digest := a3,
          round := i1,
          run_keys := s,
          seeds := s1,
          mode := i2,
          passed := i3,
          deals := o
        } c
    let i4 ← quorum.Quorum.number quorum1 link1.place
    let dithers ← audit.Rounding.dithers self s2 i4 c
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) x
    let s3 := alloc.vec.Vec.deref v
    let s4 ← audit.candidate s3 c
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) dithers
    let s5 := alloc.vec.Vec.deref v1
    let y ← audit.rounded self.params s4 s5
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) y
    let s6 := alloc.vec.Vec.deref v2
    let s7 ← audit.candidate mq c
    let field2 ← audit.less field1 s6 weight_q s7
    ok (cont (iter1, field2))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::field]: loop 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Rounding.field_loop1
  (link1 : link.Link) (iter : core.ops.range.Range Std.Usize)
  (self : audit.Rounding) (l : link.line.Line)
  (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals)) (mq : Slice field.Fq)
  (quorum1 : quorum.Quorum) (weight_q : field.Fq)
  (x : secret.Secret (alloc.vec.Vec field.Fp))
  (field1 : secret.Secret (alloc.vec.Vec field.Fq)) :
  Result (secret.Secret (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, field2) => audit.Rounding.field_loop1.body link1 self l a i a1
      a2 a3 i1 s s1 i2 i3 o mq quorum1 weight_q x iter1 field2)
    (iter, field1)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Rounding}::field]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Rounding.field
  (self : audit.Rounding) (link1 : link.Link) (cx : Slice field.Fp)
  (mq : Slice field.Fq) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let b ← audit.is_rounder quorum1 link1.place
  if b
  then
    let weight ←
      quorum.Quorum.weight field.Fp.Insts.Moulin_majority_fullFieldScalar
        quorum1 quorum.Side.Rounders link1.place
    let weight_q ←
      quorum.Quorum.weight field.Fq.Insts.Moulin_majority_fullFieldScalar
        quorum1 quorum.Side.Rounders link1.place
    let i := Slice.len cx
    let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i
    let x ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let i1 := Slice.len cx
    let x1 ←
      audit.Rounding.field_loop0 { start := 0#usize, «end» := i1 } cx weight x
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) x1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ←
      link.Link.pad_run field.Fp.Insts.Moulin_majority_fullFieldScalar link1
        (Rust.toStr "round pad") 0#usize quorum.Side.Rounders s
    let i2 := Slice.len mq
    let v2 := alloc.vec.Vec.with_capacity field.Fq i2
    let field1 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) v2
    let i3 := Slice.len mq
    let i4 ← i3 / dist.COORDINATES
    let v3 := deref_mut_back1 s1
    let x2 := deref_mut_back v3
    let field2 ←
      audit.Rounding.field_loop1 link1 { start := 0#usize, «end» := i4 } self
        link1.line link1.quorum link1.place link1.keys link1.rid link1.digest
        link1.round link1.run_keys link1.seeds link1.mode link1.passed
        link1.deals mq quorum1 weight_q x2 field1
    let (v4, deref_mut_back2) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) field2
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let s3 ←
      link.Link.pad_run field.Fq.Insts.Moulin_majority_fullFieldScalar link1
        (Rust.toStr "field pad") 0#usize quorum.Side.Rounders s2
    let v5 := deref_mut_back3 s3
    let field3 := deref_mut_back2 v5
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) field3
    let s4 := alloc.vec.Vec.deref v6
    wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s4
  else ok (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::audit::lift]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.lift_loop.body
  (params1 : params.Params) (iter : core.ops.range.Range Std.Usize)
  (x : Slice field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp))
    (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let f ← Slice.index_usize x k
    let i ← k % dist.COORDINATES
    let i1 ← params.Params.lift params1 i
    let f1 ← field.Fp.reduce i1
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let s ← Slice.update x k f2
    ok (cont (iter1, s))

/-- [moulin_majority_full::audit::lift]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.lift_loop
  (iter : core.ops.range.Range Std.Usize) (params1 : params.Params)
  (x : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, x1) => audit.lift_loop.body params1 iter1 x1)
    (iter, x)

/-- [moulin_majority_full::audit::lift]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.lift
  (params1 : params.Params) (x : Slice field.Fp) :
  Result (Slice field.Fp)
  := do
  let i := Slice.len x
  audit.lift_loop { start := 0#usize, «end» := i } params1 x

/-- [moulin_majority_full::audit::bits_of]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.bits_of (x : Std.Usize) : Result Std.U32 := do
  let i ← lift (core.num.Usize.leading_zeros x)
  core.num.Usize.BITS - i

/-- [moulin_majority_full::audit::on_row]: loop body 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.on_row_loop0_loop0.body
  (bits : Std.U8) (eight : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize eight i
    let i2 ← bits >>> i
    let i3 ← lift (i2 &&& 1#u8)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_sub 0#u64 i4)
    let i6 ← lift (i1 &&& i5)
    let sum1 ← lift (core.num.U64.wrapping_add sum i6)
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::audit::on_row]: loop 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.on_row_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) (bits : Std.U8)
  (eight : Slice Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => audit.on_row_loop0_loop0.body bits eight iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::audit::on_row]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.on_row_loop0.body
  (row : Slice Std.U8) (values : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some «at» =>
    let bits ← Slice.index_usize row «at»
    let i ← 8#usize * «at»
    let i1 ← 8#usize * «at»
    let i2 ← i1 + 8#usize
    let eight ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) values { start := i, «end» := i2 }
    let sum1 ←
      audit.on_row_loop0_loop0 { start := 0#usize, «end» := 8#usize } sum bits
        eight
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::audit::on_row]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.on_row_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U8)
  (values : Slice Std.U64) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => audit.on_row_loop0.body row values iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::audit::on_row]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.on_row
  (row : Slice Std.U8) (values : Slice Std.U64) : Result Std.U64 := do
  let i := Slice.len row
  audit.on_row_loop0 { start := 0#usize, «end» := i } row values 0#u64

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::counted]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.counted_loop0.body
  (iter : core.ops.range.Range Std.Usize) (live : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done live)
  | some c => let live1 ← alloc.vec.Vec.push live c
              ok (cont (iter1, live1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::counted]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.counted_loop0
  (iter : core.ops.range.Range Std.Usize) (live : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, live1) => audit.Drawn.counted_loop0.body iter1 live1)
    (iter, live)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::counted]: loop body 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.counted_loop1.body
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (live : alloc.vec.Vec Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool)) (hash.Stream ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, live, taken))
  | some _ =>
    let i := alloc.vec.Vec.len live
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 := alloc.vec.Vec.len live
    let i3 ← audit.bits_of i2
    let (i4, stream1) ← hash.Stream.draw 1#usize stream i1 i3
    let x ← lift (UScalar.cast .Usize i4)
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        live x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        taken i5
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.Usize) live { «end» := x }
    let rest ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
    let i6 ← x + 1#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.Usize) live { start := i6 }
    let rest1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize rest s1
    let taken1 := index_mut_back true
    ok (cont (iter1, stream1, rest1, taken1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::counted]: loop 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.counted_loop1
  (iter : core.ops.range.Range Std.Usize) (stream : hash.Stream)
  (live : alloc.vec.Vec Std.Usize) (taken : alloc.vec.Vec Bool) :
  Result (hash.Stream × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, stream1, live1, taken1) => audit.Drawn.counted_loop1.body
      iter1 stream1 live1 taken1)
    (iter, stream, live, taken)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::counted]: loop body 2:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.counted_loop2.body
  (taken : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (audited : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done audited)
  | some c =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) taken c
    if b
    then
      let audited1 ← alloc.vec.Vec.push audited c
      ok (cont (iter1, audited1))
    else ok (cont (iter1, audited))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::counted]: loop 2:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.counted_loop2
  (iter : core.ops.range.Range Std.Usize) (taken : alloc.vec.Vec Bool)
  (audited : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, audited1) => audit.Drawn.counted_loop2.body taken iter1
      audited1)
    (iter, audited)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::counted]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.counted
  (rid : Array Std.U8 64#usize) (second_salt : Slice Std.U8)
  (a : Array Std.Usize 2#usize) (signers : Bool) :
  Result audit.Drawn
  := do
  let count ← Array.index_usize a 0#usize
  let candidates ← Array.index_usize a 1#usize
  let s ← lift (Array.to_slice rid)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, second_salt ]))
  let stream ← hash.g (Rust.toStr "audit") s1
  let taken ← alloc.vec.from_elem core.clone.CloneBool false candidates
  let live ←
    audit.Drawn.counted_loop0 { start := 0#usize, «end» := candidates }
      (alloc.vec.Vec.new Std.Usize)
  let (stream1, live1, taken1) ←
    audit.Drawn.counted_loop1 { start := 0#usize, «end» := count } stream live
      taken
  let i ← audit.ROWS * dist.COORDINATES
  let i1 ← i / 8#usize
  let i2 ← i1 * count
  let rows ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let audited ←
    audit.Drawn.counted_loop2 { start := 0#usize, «end» := candidates } taken1
      (alloc.vec.Vec.new Std.Usize)
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
  let (_, s3) ← hash.Stream.fill stream1 s2
  let rows1 := deref_mut_back s3
  ok { audited, live := live1, rows := rows1, signers }

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::new]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.new
  (rid : Array Std.U8 64#usize) (second_salt : Slice Std.U8)
  (attempts : Std.Usize) :
  Result audit.Drawn
  := do
  let i ← audit.audits task.Kind.Batch attempts
  let i1 ← audit.candidates task.Kind.Batch attempts
  audit.Drawn.counted rid second_salt (Array.make 2#usize [ i, i1 ]) false

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::packed]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.packed
  (rid : Array Std.U8 64#usize) (second_salt : Slice Std.U8)
  (attempts : Std.Usize) :
  Result audit.Drawn
  := do
  let i ← audit.audits task.Kind.Packed attempts
  let i1 ← audit.candidates task.Kind.Packed attempts
  audit.Drawn.counted rid second_salt (Array.make 2#usize [ i, i1 ]) true

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::of]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.of_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (v : alloc.vec.Vec Std.Usize)
  (all : Slice F) (iter : core.ops.range.Range Std.Usize)
  (values : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let s ← audit.candidate all i
    let values1 ←
      secret.SecretVec.extend_from_slice
        fieldScalarInst.zeroizeDefaultIsZeroesInst values s
    ok (cont (iter1, values1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::of]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.of_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (all : Slice F) (values : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, values1) => audit.Drawn.of_loop.body fieldScalarInst v all
      iter1 values1)
    (iter, values)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::of]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.of
  {F : Type} (fieldScalarInst : field.Scalar F) (self : audit.Drawn)
  (all : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i := alloc.vec.Vec.len self.audited
  let i1 ← dist.COORDINATES * i
  let v := alloc.vec.Vec.with_capacity F i1
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i2 := alloc.vec.Vec.len self.audited
  audit.Drawn.of_loop fieldScalarInst { start := 0#usize, «end» := i2 }
    self.audited all values

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::on_rows]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.on_rows_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (iter : core.ops.range.Range Std.Usize)
  (words : secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.U64))) (secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some k =>
    let t ← Slice.index_usize values k
    let i ← fieldScalarInst.value t
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) words
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        k
    let v1 := index_mut_back i
    let words1 := deref_mut_back v1
    ok (cont (iter1, words1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::on_rows]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.on_rows_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (words : secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, words1) => audit.Drawn.on_rows_loop0.body fieldScalarInst
      values iter1 words1)
    (iter, words)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::on_rows]: loop body 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.on_rows_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (self : audit.Drawn)
  (words : secret.Secret (alloc.vec.Vec Std.U64)) (bytes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some r =>
    let i ← bytes * r
    let i1 ← r + 1#usize
    let i2 ← bytes * i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.rows { start := i, «end» := i2 }
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) words
    let s1 := alloc.vec.Vec.deref v
    let i3 ← audit.on_row s s1
    let t ← fieldScalarInst.reduce i3
    let sums1 ←
      secret.SecretVec.push fieldScalarInst.zeroizeDefaultIsZeroesInst sums t
    ok (cont (iter1, sums1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::on_rows]: loop 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.on_rows_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (self : audit.Drawn)
  (words : secret.Secret (alloc.vec.Vec Std.U64))
  (sums : secret.Secret (alloc.vec.Vec F)) (bytes : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, sums1) => audit.Drawn.on_rows_loop1.body fieldScalarInst self
      words bytes iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::on_rows]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.on_rows
  {F : Type} (fieldScalarInst : field.Scalar F) (self : audit.Drawn)
  (values : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len values
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let words ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let v1 := alloc.vec.Vec.with_capacity F audit.ROWS
  let sums ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  let i1 := Slice.len values
  let words1 ←
    audit.Drawn.on_rows_loop0 fieldScalarInst { start := 0#usize, «end» := i1 }
      values words
  let i2 := Slice.len values
  let bytes ← i2 / 8#usize
  audit.Drawn.on_rows_loop1 fieldScalarInst
    { start := 0#usize, «end» := audit.ROWS } self words1 sums bytes

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::fields]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.fields
  (self : audit.Drawn) : Result (alloc.vec.Vec wire.Field) := do
  let i := alloc.vec.Vec.len self.audited
  let i1 ← link.RUN_KEY * i
  let v ← wire.Vector.bytes i1
  let fields := alloc.vec.Vec.with_capacity wire.Field 2#usize
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let v1 ← alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone s
  let f ← wire.Field.of wire.Route.Told v1
  let f1 ← wire.Field.impl.from f quorum.Side.Rounders
  let fields1 ← alloc.vec.Vec.push fields f1
  let v2 ← wire.Vector.values audit.ROWS
  let v3 ← wire.Vector.values_q audit.ROWS
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ v2, v3 ]))
  let v4 ← alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone s1
  let rows ← wire.Field.of wire.Route.Told v4
  if self.signers
  then
    let rows1 ← wire.Field.between rows quorum.Side.Signers quorum.Side.Old
    alloc.vec.Vec.push fields1 rows1
  else alloc.vec.Vec.push fields1 rows

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::entries]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.entries_loop.body
  (self : audit.Drawn) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum)
  (i : Std.Usize) (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (iter : core.ops.range.Range Std.Usize) (seeds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done seeds)
  | some k =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.audited k
    let s2 ←
      link.Link.seed
        {
          line := l,
          quorum := a,
          place := i,
          keys := a1,
          rid := a2,
          digest := a3,
          round := i1,
          run_keys := s,
          seeds := s1,
          mode := i2,
          passed := i3,
          deals := o
        } i4
    let seeds1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 seeds s2
    ok (cont (iter1, seeds1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::entries]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.entries_loop
  (iter : core.ops.range.Range Std.Usize) (self : audit.Drawn)
  (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (i : Std.Usize)
  (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8)))
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U8))
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U64) (i3 : Std.U64)
  (o : Option (alloc.sync.Arc packed.deal.PackedDeals))
  (seeds : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, seeds1) => audit.Drawn.entries_loop.body self l a i a1 a2 a3
      i1 s s1 i2 i3 o iter1 seeds1)
    (iter, seeds)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::entries]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.entries
  (self : audit.Drawn) (link1 : link.Link) (params1 : params.Params)
  (points : dealt.Points) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) points.kept
  let s := alloc.vec.Vec.deref v
  let lifted ←
    audit.Drawn.of field.Fp.Insts.Moulin_majority_fullFieldScalar self s
  let (v1, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) lifted
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s2 ← audit.lift params1 s1
  let v2 := deref_mut_back1 s2
  let lifted1 := deref_mut_back v2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) lifted1
  let s3 := alloc.vec.Vec.deref v3
  let s4 ←
    audit.Drawn.on_rows field.Fp.Insts.Moulin_majority_fullFieldScalar self s3
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v4
  let v5 ← wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s5
  let first ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v5
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) points.kept_q
  let s6 := alloc.vec.Vec.deref v6
  let s7 ←
    audit.Drawn.of field.Fq.Insts.Moulin_majority_fullFieldScalar self s6
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) s7
  let s8 := alloc.vec.Vec.deref v7
  let s9 ←
    audit.Drawn.on_rows field.Fq.Insts.Moulin_majority_fullFieldScalar self s8
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) s9
  let s10 := alloc.vec.Vec.deref v8
  let v9 ← wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s10
  let second ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v9
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let b ← audit.is_rounder q link1.place
  let (self1, count) ←
    if b
    then let count1 := alloc.vec.Vec.len self.audited
         ok (self, count1)
    else ok (self, 0#usize)
  let i ← link.RUN_KEY * count
  let seeds := alloc.vec.Vec.with_capacity Std.U8 i
  let seeds1 ←
    audit.Drawn.entries_loop { start := 0#usize, «end» := count } self1
      link1.line link1.quorum link1.place link1.keys link1.rid link1.digest
      link1.round link1.run_keys link1.seeds link1.mode link1.passed
      link1.deals seeds
  let v10 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) first
  let i1 := alloc.vec.Vec.len v10
  let v11 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) second
  let i2 := alloc.vec.Vec.len v11
  let i3 ← i1 + i2
  let rows := alloc.vec.Vec.with_capacity Std.U8 i3
  let v12 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) first
  let s11 := alloc.vec.Vec.deref v12
  let rows1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 rows s11
  let v13 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) second
  let s12 := alloc.vec.Vec.deref v13
  let rows2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 rows1 s12
  let entries := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 2#usize
  let entries1 ← alloc.vec.Vec.push entries seeds1
  alloc.vec.Vec.push entries1 rows2

/-- [moulin_majority_full::audit::seed]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.seed
  (seeds : Slice Std.U8) (k : Std.Usize) : Result (Slice Std.U8) := do
  let i ← link.RUN_KEY * k
  let i1 ← k + 1#usize
  let i2 ← link.RUN_KEY * i1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) seeds { start := i, «end» := i2 }

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::bound]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.bound_loop.body
  (v : alloc.vec.Vec Std.Usize) (seeds : Slice Std.U8) (nonce : Slice Std.U8)
  (party : Std.U16) (hashes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let s ← audit.seed seeds k
    let a ← audit.seed_hash s nonce party c
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let i ← link.TOLD * c
    let i1 ← c + 1#usize
    let i2 ← link.TOLD * i1
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) hashes { start := i, «end» := i2 }
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 s2
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::bound]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.bound_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (seeds : Slice Std.U8) (nonce : Slice Std.U8) (party : Std.U16)
  (hashes : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => audit.Drawn.bound_loop.body v seeds nonce party hashes iter1)
    iter

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::bound]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.bound
  (self : audit.Drawn) (seeds : Slice Std.U8) (nonce : Slice Std.U8)
  (party : Std.U16) (hashes : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.audited
  audit.Drawn.bound_loop { start := 0#usize, «end» := i } self.audited seeds
    nonce party hashes

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::failing]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.failing_loop.body
  (self : audit.Drawn) (quorum1 : quorum.Quorum)
  (first : link.received.Received) (seeds : Slice (alloc.vec.Vec Std.U8))
  (hashes : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (identified : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done identified)
  | some i =>
    let v ← Slice.index_usize seeds i
    let s := alloc.vec.Vec.deref v
    let s1 ← link.received.Received.entry first 0#usize i
    let i1 ← quorum.Quorum.number quorum1 i
    let v1 ← Slice.index_usize hashes i
    let s2 := alloc.vec.Vec.deref v1
    let b ← audit.Drawn.bound self s s1 i1 s2
    if b
    then ok (cont (iter1, identified))
    else
      let identified1 ← alloc.vec.Vec.push identified i
      ok (cont (iter1, identified1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::failing]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.failing_loop
  (iter : core.ops.range.Range Std.Usize) (self : audit.Drawn)
  (quorum1 : quorum.Quorum) (first : link.received.Received)
  (seeds : Slice (alloc.vec.Vec Std.U8))
  (hashes : Slice (alloc.vec.Vec Std.U8))
  (identified : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, identified1) => audit.Drawn.failing_loop.body self quorum1
      first seeds hashes iter1 identified1)
    (iter, identified)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::failing]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.failing
  (self : audit.Drawn) (quorum1 : quorum.Quorum)
  (first : link.received.Received) (seeds : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let hashes ← link.received.Received.impl.held first 1#usize
  let iter ← quorum.Quorum.places quorum1 quorum.Side.Rounders
  audit.Drawn.failing_loop iter self quorum1 first seeds hashes
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority_full::audit::add_small]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.add_small_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (integers : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some g =>
    let t ← Slice.index_usize values g
    let i ← Slice.index_usize integers g
    let t1 ← fieldScalarInst.small i
    let t2 ← fieldScalarInst.coreopsarithAddInst.add t t1
    let s ← Slice.update values g t2
    ok (cont (iter1, s))

/-- [moulin_majority_full::audit::add_small]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.add_small_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (integers : Slice Std.I64) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, values1) => audit.add_small_loop.body fieldScalarInst integers
      iter1 values1)
    (iter, values)

/-- [moulin_majority_full::audit::add_small]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.add_small
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (integers : Slice Std.I64) :
  Result (Slice F)
  := do
  let i := Slice.len values
  audit.add_small_loop fieldScalarInst { start := 0#usize, «end» := i } values
    integers

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::dithers]: loop body 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.dithers_loop0_loop0.body
  (v : alloc.vec.Vec Std.Usize) (quorum1 : quorum.Quorum) (on : audit.Rounding)
  (seeds : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xi : alloc.vec.Vec field.Fp)
  (xi_q : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × (alloc.vec.Vec field.Fq)) ((alloc.vec.Vec field.Fp) ×
    (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xi, xi_q))
  | some k =>
    let v1 ← Slice.index_usize seeds i
    let s := alloc.vec.Vec.deref v1
    let s1 ← audit.seed s k
    let i1 ← quorum.Quorum.number quorum1 i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let dithers ← audit.Rounding.dithers on s1 i1 i2
    let i3 ← dist.COORDINATES * k
    let i4 ← k + 1#usize
    let i5 ← dist.COORDINATES * i4
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) xi { start := i3, «end» := i5 }
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) dithers
    let s3 := alloc.vec.Vec.deref v2
    let s4 ←
      audit.add_small field.Fp.Insts.Moulin_majority_fullFieldScalar s2 s3
    let i6 ← dist.COORDINATES * k
    let i7 ← k + 1#usize
    let i8 ← dist.COORDINATES * i7
    let (s5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fq) xi_q { start := i6, «end» := i8 }
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) dithers
    let s6 := alloc.vec.Vec.deref v3
    let s7 ←
      audit.add_small field.Fq.Insts.Moulin_majority_fullFieldScalar s5 s6
    let xi_q1 := index_mut_back1 s7
    let xi1 := index_mut_back s4
    ok (cont (iter1, xi1, xi_q1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::dithers]: loop 1:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.dithers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (quorum1 : quorum.Quorum) (on : audit.Rounding)
  (seeds : Slice (alloc.vec.Vec Std.U8)) (xi : alloc.vec.Vec field.Fp)
  (xi_q : alloc.vec.Vec field.Fq) (i : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, xi1, xi_q1) => audit.Drawn.dithers_loop0_loop0.body v quorum1
      on seeds i iter1 xi1 xi_q1)
    (iter, xi, xi_q)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::dithers]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.dithers_loop0.body
  (v : alloc.vec.Vec Std.Usize) (quorum1 : quorum.Quorum) (on : audit.Rounding)
  (seeds : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (xi : alloc.vec.Vec field.Fp)
  (xi_q : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × (alloc.vec.Vec field.Fq)) ((alloc.vec.Vec field.Fp) ×
    (alloc.vec.Vec field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xi, xi_q))
  | some i =>
    let i1 := alloc.vec.Vec.len v
    let (xi1, xi_q1) ←
      audit.Drawn.dithers_loop0_loop0 { start := 0#usize, «end» := i1 } v
        quorum1 on seeds xi xi_q i
    ok (cont (iter1, xi1, xi_q1))

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::dithers]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.dithers_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (quorum1 : quorum.Quorum) (on : audit.Rounding)
  (seeds : Slice (alloc.vec.Vec Std.U8)) (xi : alloc.vec.Vec field.Fp)
  (xi_q : alloc.vec.Vec field.Fq) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fq))
  := do
  loop
    (fun (iter1, xi1, xi_q1) => audit.Drawn.dithers_loop0.body v quorum1 on
      seeds iter1 xi1 xi_q1)
    (iter, xi, xi_q)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::dithers]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.dithers
  (self : audit.Drawn) (quorum1 : quorum.Quorum) (on : audit.Rounding)
  (seeds : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fq))
  := do
  let i := alloc.vec.Vec.len self.audited
  let count ← dist.COORDINATES * i
  let xi ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO count
  let xi_q ←
    alloc.vec.from_elem field.Fq.Insts.CoreCloneClone field.Fq.ZERO count
  let iter ← quorum.Quorum.places quorum1 quorum.Side.Rounders
  audit.Drawn.dithers_loop0 iter self.audited quorum1 on seeds xi xi_q

/-- [moulin_majority_full::audit::small]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.small (left : Std.I128) (count : Std.Usize) : Result Bool := do
  let left1 ← if left < 0#i128
              then -. left
              else ok left
  let size ← lift (IScalar.hcast .U128 left1)
  let i ← 1#u128 <<< 59#i32
  if size < i
  then
    let i1 ← 500#u128 * size
    let i2 ← i1 * size
    let i3 ← lift (UScalar.cast .U128 count)
    let i4 ← 8027#u128 * i3
    let i5 ← field.P
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i4 * i6
    let i8 ← field.P
    let i9 ← lift (UScalar.cast .U128 i8)
    let i10 ← i7 * i9
    ok (i2 <= i10)
  else ok false

/-- [moulin_majority_full::audit::joined]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.joined (x : field.Fp) (y : field.Fq) : Result Std.I128 := do
  let i ← field.P
  let i1 ← lift (UScalar.hcast .I128 i)
  let i2 ← lift (UScalar.hcast .I128 field.Q)
  let whole ← i1 * i2
  let i3 ← field.Fp.value x
  let i4 ← lift (UScalar.hcast .I128 i3)
  let i5 ← field.P
  let i6 ← lift (UScalar.hcast .I128 i5)
  let i7 ← field.Fp.value x
  let f ← field.Fq.reduce i7
  let f1 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub y f
  let i8 ← field.Fq.value f1
  let i9 ← lift (UScalar.hcast .I128 i8)
  let i10 ← i6 * i9
  let sum ← i4 + i10
  let i11 ← whole / 2#i128
  if sum > i11
  then sum - whole
  else ok sum

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::rows_small]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.Drawn.rows_small_loop.body
  (a : Slice field.Fp) (b : Slice field.Fq)
  (xi : secret.Secret (alloc.vec.Vec field.Fp))
  (xi_q : secret.Secret (alloc.vec.Vec field.Fq))
  (dy : secret.Secret (alloc.vec.Vec field.Fq)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some r =>
    let i ← lift (UScalar.hcast .I64 field.Q)
    let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i
    let f1 ← Slice.index_usize a r
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← field.Fp.Insts.CoreOpsArithNegFp.neg f2
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) xi
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v r
    let f5 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f4
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) dy
    let f6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v1 r
    let f7 ← Slice.index_usize b r
    let f8 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f6 f7
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) xi_q
    let f9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fq) v2 r
    let f10 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f8 f9
    let i1 ← audit.joined f5 f10
    let b1 ← audit.small i1 count
    if b1
    then ok (cont iter1)
    else ok (done false)

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::rows_small]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.Drawn.rows_small_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp)
  (b : Slice field.Fq) (xi : secret.Secret (alloc.vec.Vec field.Fp))
  (xi_q : secret.Secret (alloc.vec.Vec field.Fq))
  (dy : secret.Secret (alloc.vec.Vec field.Fq)) (count : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => audit.Drawn.rows_small_loop.body a b xi xi_q dy count iter1)
    iter

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::rows_small]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.rows_small
  (self : audit.Drawn) (quorum1 : quorum.Quorum) (on : audit.Rounding)
  (dy : Slice field.Fq) (seeds : Slice (alloc.vec.Vec Std.U8))
  (a : Slice field.Fp) (b : Slice field.Fq) :
  Result Bool
  := do
  let (xi, xi_q) ← audit.Drawn.dithers self quorum1 on seeds
  let s := alloc.vec.Vec.deref xi
  let xi1 ←
    audit.Drawn.on_rows field.Fp.Insts.Moulin_majority_fullFieldScalar self s
  let s1 := alloc.vec.Vec.deref xi_q
  let xi_q1 ←
    audit.Drawn.on_rows field.Fq.Insts.Moulin_majority_fullFieldScalar self s1
  let s2 ←
    audit.Drawn.of field.Fq.Insts.Moulin_majority_fullFieldScalar self dy
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v
  let dy1 ←
    audit.Drawn.on_rows field.Fq.Insts.Moulin_majority_fullFieldScalar self s3
  let i := alloc.vec.Vec.len self.audited
  let i1 ← dist.COORDINATES * i
  let r ← quorum.Quorum.places quorum1 quorum.Side.Rounders
  let count ← i1 * r.end
  audit.Drawn.rows_small_loop { start := 0#usize, «end» := audit.ROWS } a b xi1
    xi_q1 dy1 count

/-- [moulin_majority_full::audit::at_zero]: loop body 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.audit.at_zero_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (entries : Slice (alloc.vec.Vec Std.U8)) (start : Std.Usize)
  («end» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let v ← Slice.index_usize entries i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start, «end» }
    let rows1 ← wire.read_into fieldScalarInst s rows
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::audit::at_zero]: loop 0:
    Source: 'moulin/majority-full/src/audit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.audit.at_zero_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice (alloc.vec.Vec Std.U8)) (start : Std.Usize)
  (rows : alloc.vec.Vec F) («end» : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => audit.at_zero_loop.body fieldScalarInst entries
      start «end» iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::audit::at_zero]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.at_zero
  {F : Type} (fieldScalarInst : field.Scalar F) (quorum1 : quorum.Quorum)
  (entries : Slice (alloc.vec.Vec Std.U8)) (start : Std.Usize) :
  Result ((alloc.vec.Vec F) × (Option Std.Usize))
  := do
  let i ← audit.ROWS * quorum1.w
  let rows := alloc.vec.Vec.with_capacity F i
  let v ← wire.Vector.of fieldScalarInst audit.ROWS
  let i1 ← wire.Vector.len v
  let «end» ← start + i1
  let rows1 ←
    audit.at_zero_loop fieldScalarInst { start := 0#usize, «end» := quorum1.w }
      entries start rows «end»
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      quorum1.old { «end» := quorum1.w }
  let f ← shamir.Fit.at_zero fieldScalarInst s quorum1.f
  let s1 := alloc.vec.Vec.deref rows1
  shamir.Fit.read fieldScalarInst f s1

/-- [moulin_majority_full::audit::{moulin_majority_full::audit::Drawn}::test]:
    Source: 'moulin/majority-full/src/audit.rs' -/
def _root_.moulin_majority_full.audit.Drawn.test
  (self : audit.Drawn) (relay : coordinator.Relay) (on : audit.Rounding)
  (first : link.received.Received) (dy : Slice field.Fq)
  (told : link.received.Received) :
  Result ((core.result.Result Unit End) × coordinator.Relay)
  := do
  let seeds ← link.received.Received.impl.held told 1#usize
  let rows ← link.received.Received.impl.held told 2#usize
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global relay.quorum
  let identified ← audit.Drawn.failing self q first seeds
  let s := alloc.vec.Vec.deref identified
  let relay1 ← coordinator.Relay.name relay s
  let b ← alloc.vec.Vec.is_empty Global identified
  let r ← check Test.AuditedRounding b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← wire.Vector.values audit.ROWS
    let middle ← wire.Vector.len v
    let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global relay1.quorum
    let (a, off) ←
      audit.at_zero field.Fp.Insts.Moulin_majority_fullFieldScalar q1 rows
        0#usize
    let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global relay1.quorum
    let (b1, off_q) ←
      audit.at_zero field.Fq.Insts.Moulin_majority_fullFieldScalar q2 rows
        middle
    let b2 := core.option.Option.is_none off
    let b3 ← if b2
             then ok (core.option.Option.is_none off_q)
             else ok false
    let r1 ← check Test.AuditedRounding b3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let q3 ←
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global relay1.quorum
      let s1 := alloc.vec.Vec.deref a
      let s2 := alloc.vec.Vec.deref b1
      let b4 ← audit.Drawn.rows_small self q3 on dy seeds s1 s2
      let r2 ← check Test.AuditedRounding b4
      ok (r2, relay1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, relay1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, relay1)

end moulin_majority_full
