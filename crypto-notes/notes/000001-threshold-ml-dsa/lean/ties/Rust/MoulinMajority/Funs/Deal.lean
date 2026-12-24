-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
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

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::count]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.count
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : deal.Deal) :
  Result Std.Usize
  := do
  let i ← moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  let i1 ← moulin_corefieldScalarInst.MODULUS
  let i2 ← if i1 = i
           then ok 0#usize
           else ok 1#usize
  Array.index_usize self.counts i2

/-- [moulin_majority::deal::per]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.per (n : Std.Usize) (c : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil n c

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::dealings]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.dealings
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : deal.Deal) (group1 : group.Group) :
  Result Std.Usize
  := do
  let i ← deal.Deal.count moulin_corefieldScalarInst self
  let v ← group.Group.dealers group1
  let i1 := alloc.vec.Vec.len v
  let i2 ← i1 - group1.f
  deal.per i i2

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::name]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.name (kept : Bool) : Result (alloc.vec.Vec Std.U8) := do
  if kept
  then
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 107#u8, 101#u8, 112#u8, 116#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s
  else
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 112#u8, 108#u8, 97#u8, 105#u8, 110#u8 ]))
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_majority::deal::vandermonde]: loop body 1:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.vandermonde_loop0_loop0.body
  {F : Type} (column : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some r =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec F)) rows r
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) column r
    let v1 ← alloc.vec.Vec.push v t
    let rows1 := index_mut_back v1
    ok (cont (iter1, rows1))

/-- [moulin_majority::deal::vandermonde]: loop 1:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.vandermonde_loop0_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (column : alloc.vec.Vec F) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => deal.vandermonde_loop0_loop0.body column iter1
      rows1)
    (iter, rows)

/-- [moulin_majority::deal::vandermonde]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.vandermonde_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (points : Slice Std.U8) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some d =>
    let i ← Slice.index_usize points d
    let i1 ← lift (UScalar.hcast .I64 i)
    let t ← moulin_corefieldScalarInst.small i1
    let column ← moulin_core.shamir.powers moulin_corefieldScalarInst t width
    let rows1 ←
      deal.vandermonde_loop0_loop0 { start := 0#usize, «end» := width } rows
        column
    ok (cont (iter1, rows1))

/-- [moulin_majority::deal::vandermonde]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.vandermonde_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U8)
  (width : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => deal.vandermonde_loop0.body
      moulin_corefieldScalarInst points width iter1 rows1)
    (iter, rows)

/-- [moulin_majority::deal::vandermonde]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.vandermonde
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (points : Slice Std.U8) (width : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let rows ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst)
      (alloc.vec.Vec.new F) width
  let i := Slice.len points
  deal.vandermonde_loop0 moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } points width rows

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::points]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.Deal.points_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (own : Slice F) (v : alloc.vec.Vec wire.Field)
  (c : wire.Cut) (c1 : wire.Cut) (n : Std.Usize) (start : Std.Usize)
  (piece : Std.Usize) (count : Std.Usize) (dealers : alloc.vec.Vec Std.Usize)
  (sources : alloc.vec.Vec Std.Usize) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (held : moulin_core.secret.Secret (alloc.vec.Vec F))
  (seeded : alloc.vec.Vec (Array Std.Usize 2#usize))
  (seeded_at : alloc.vec.Vec Std.Usize)
  (sent : alloc.vec.Vec (Array Std.Usize 2#usize))
  (sent_at : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F)) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize))
    ((moulin_core.secret.Secret (alloc.vec.Vec F)) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, seeded, seeded_at, sent, sent_at))
  | some d =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers d
    if i = ch.me
    then
      let held1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst held own
      ok (cont (iter1, held1, seeded, seeded_at, sent, sent_at))
    else
      let s := alloc.vec.Vec.deref sources
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          dealers d
      let b ← group.has s i1
      if b
      then
        let i2 := alloc.vec.Vec.len sent
        let s1 ←
          wire.Landed.piece { fields := v, common := c, «private» := c1 } n i2
            piece
        let i3 ← start + length
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s1
            { start, «end» := i3 }
        let (v1, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) held
        let v2 ← moulin_core.pack.read_into moulin_corefieldScalarInst s2 v1
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            dealers d
        let sent1 ←
          alloc.vec.Vec.push sent (Array.make 2#usize [ i4, ch.me ] : Array
            Std.Usize 2#usize)
        let i5 ← count * d
        let sent_at1 ← alloc.vec.Vec.push sent_at i5
        let held1 := deref_mut_back v2
        ok (cont (iter1, held1, seeded, seeded_at, sent1, sent_at1))
      else
        let t ← moulin_corefieldScalarInst.ZERO
        let v1 ←
          alloc.vec.from_elem
            moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst t count
        let s1 := alloc.vec.Vec.deref v1
        let held1 ←
          moulin_core.secret.SecretVec.extend_from_slice
            moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst held s1
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            dealers d
        let seeded1 ←
          alloc.vec.Vec.push seeded (Array.make 2#usize [ i2, ch.me ] : Array
            Std.Usize 2#usize)
        let i3 ← count * d
        let seeded_at1 ← alloc.vec.Vec.push seeded_at i3
        ok (cont (iter1, held1, seeded1, seeded_at1, sent, sent_at))

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::points]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.Deal.points_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (iter : core.ops.range.Range Std.Usize)
  (own : Slice F) (v : alloc.vec.Vec wire.Field) (c : wire.Cut) (c1 : wire.Cut)
  (n : Std.Usize) (start : Std.Usize) (piece : Std.Usize) (count : Std.Usize)
  (dealers : alloc.vec.Vec Std.Usize) (sources : alloc.vec.Vec Std.Usize)
  (length : Std.Usize) (held : moulin_core.secret.Secret (alloc.vec.Vec F))
  (seeded : alloc.vec.Vec (Array Std.Usize 2#usize))
  (seeded_at : alloc.vec.Vec Std.Usize)
  (sent : alloc.vec.Vec (Array Std.Usize 2#usize))
  (sent_at : alloc.vec.Vec Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec F)) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, held1, seeded1, seeded_at1, sent1, sent_at1) =>
      deal.Deal.points_loop.body moulin_corefieldScalarInst ch own v c c1 n
      start piece count dealers sources length iter1 held1 seeded1 seeded_at1
      sent1 sent_at1)
    (iter, held, seeded, seeded_at, sent, sent_at)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::points]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.points
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : deal.Deal) (ch : channel.Channel) (own : Slice F)
  (landed : wire.Landed) (n : Std.Usize) (start : Std.Usize)
  (piece : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let count ← deal.Deal.dealings moulin_corefieldScalarInst self ch.group
  let dealers ← group.Group.dealers ch.group
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
      landed.fields n
  let sources ← wire.Field.sources f ch.me
  let v ← moulin_core.pack.Vector.of moulin_corefieldScalarInst count
  let length ← moulin_core.pack.Vector.len v
  let i := alloc.vec.Vec.len dealers
  let i1 ← count * i
  let i2 ← i1 + 1#usize
  let v1 := alloc.vec.Vec.with_capacity F i2
  let held ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  let i3 := alloc.vec.Vec.len dealers
  let (held1, seeded, seeded_at, sent, sent_at) ←
    deal.Deal.points_loop moulin_corefieldScalarInst ch
      { start := 0#usize, «end» := i3 } own landed.fields landed.common
      landed.private n start piece count dealers sources length held
      (alloc.vec.Vec.new (Array Std.Usize 2#usize)) (alloc.vec.Vec.new
      Std.Usize) (alloc.vec.Vec.new (Array Std.Usize 2#usize))
      (alloc.vec.Vec.new Std.Usize)
  let v2 ← deal.Deal.name self.kept
  let s := alloc.vec.Vec.deref v2
  let s1 := alloc.vec.Vec.deref seeded
  let (v3, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) held1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s3 := alloc.vec.Vec.deref seeded_at
  let s4 ←
    channel.Channel.draw moulin_corefieldScalarInst ch suite.POINT s s1 true
      count s2 s3
  let v4 ← deal.Deal.name self.kept
  let s5 := alloc.vec.Vec.deref v4
  let s6 := alloc.vec.Vec.deref sent
  let v5 := deref_mut_back1 s4
  let held2 := deref_mut_back v5
  let (v6, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) held2
  let (s7, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
  let s8 := alloc.vec.Vec.deref sent_at
  let s9 ←
    channel.Channel.draw moulin_corefieldScalarInst ch suite.DEAL s5 s6 false
      count s7 s8
  let i4 := alloc.vec.Vec.len dealers
  let width ← i4 - ch.group.f
  let i5 ← deal.Deal.count moulin_corefieldScalarInst self
  let t ← moulin_corefieldScalarInst.ZERO
  let v7 ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t i5
  let points ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v7
  let v8 := deref_mut_back3 s9
  let held3 := deref_mut_back2 v8
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) held3
  let s10 := alloc.vec.Vec.deref v9
  let s11 := alloc.vec.Vec.deref dealers
  let v10 ← group.Group.points ch.group s11
  let s12 := alloc.vec.Vec.deref v10
  let v11 ← deal.vandermonde moulin_corefieldScalarInst s12 width
  let s13 := alloc.vec.Vec.deref v11
  let (v12, deref_mut_back4) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) points
  let (s14, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v12)
  let s15 ←
    moulin_core.shamir.mix moulin_corefieldScalarInst s10 count s13 s14
      (Array.make 2#usize [ width, 1#usize ])
  let v13 := deref_mut_back5 s15
  ok (deref_mut_back4 v13)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::receivers]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.receivers
  (self : deal.Deal) (group1 : group.Group) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  if self.kept
  then
    if group1.new > 0#usize
    then group.Group.news group1
    else group.Group.olds group1
  else group.Group.dealers group1

/-- [moulin_majority::deal::none]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.none
  :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  ok (s, s1)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::take]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.take
  (self : deal.Deal) (ch : channel.Channel)
  (own : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
  (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  (landed : wire.Landed) (n : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let v ← deal.Deal.receivers self ch.group
  let s := alloc.vec.Vec.deref v
  let b ← channel.Channel.among ch s
  if b
  then
    let i ←
      deal.Deal.dealings moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self
        ch.group
    let v1 ← moulin_core.pack.Vector.values i
    let p ← moulin_core.pack.Vector.len v1
    let i1 ←
      deal.Deal.dealings moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self
        ch.group
    let v2 ← moulin_core.pack.Vector.values_q i1
    let i2 ← moulin_core.pack.Vector.len v2
    let piece ← p + i2
    let (s1, s2) := own
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let s3 := alloc.vec.Vec.deref v3
    let s4 ←
      deal.Deal.points moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self
        ch s3 landed n 0#usize piece
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
    let s5 := alloc.vec.Vec.deref v4
    let s6 ←
      deal.Deal.points moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self
        ch s5 landed n p piece
    ok (s4, s6)
  else deal.none

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::to_new]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.to_new
  (self : deal.Deal) (group1 : group.Group) : Result Bool := do
  if self.kept
  then ok (group1.new > 0#usize)
  else ok false

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::seeded]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.Deal.seeded_loop.body
  (circle : alloc.vec.Vec Std.Usize) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← start + k
    let i1 := alloc.vec.Vec.len circle
    let i2 ← i % i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        circle i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::seeded]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.Deal.seeded_loop
  (iter : core.ops.range.Range Std.Usize) (circle : alloc.vec.Vec Std.Usize)
  (start : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => deal.Deal.seeded_loop.body circle start iter1 out1)
    (iter, out)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::seeded]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.seeded
  (self : deal.Deal) (group1 : group.Group) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let dealers ← group.Group.dealers group1
  let to_new ← deal.Deal.to_new self group1
  let circle ←
    if to_new
    then group.Group.news group1
    else group.Group.dealers group1
  let s := alloc.vec.Vec.deref dealers
  let i1 ← group.position s i
  let start ← i1 + 1#usize
  let i2 ← if to_new
           then group1.new_f + 1#usize
           else group1.f + 1#usize
  deal.Deal.seeded_loop { start := 0#usize, «end» := i2 } circle start
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::unseeded]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.Deal.unseeded_loop.body
  (i : Std.Usize) (receivers : alloc.vec.Vec Std.Usize)
  (seeded : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        receivers k
    if i1 != i
    then
      let s := alloc.vec.Vec.deref seeded
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          receivers k
      let b ← group.has s i2
      if b
      then ok (cont (iter1, out))
      else
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            receivers k
        let out1 ← alloc.vec.Vec.push out i3
        ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::unseeded]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.Deal.unseeded_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (receivers : alloc.vec.Vec Std.Usize) (seeded : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => deal.Deal.unseeded_loop.body i receivers seeded iter1
      out1)
    (iter, out)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::unseeded]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.unseeded
  (self : deal.Deal) (group1 : group.Group) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let receivers ← deal.Deal.receivers self group1
  let seeded ← deal.Deal.seeded self group1 i
  let i1 := alloc.vec.Vec.len receivers
  deal.Deal.unseeded_loop { start := 0#usize, «end» := i1 } i receivers seeded
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::deal::weights]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.weights_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (points : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let i ← Slice.index_usize points k
    let i1 ← lift (UScalar.hcast .I64 i)
    let t ← moulin_corefieldScalarInst.small i1
    let v ← moulin_core.shamir.lagrange moulin_corefieldScalarInst nodes t
    let weights1 ← alloc.vec.Vec.push weights v
    ok (cont (iter1, weights1))

/-- [moulin_majority::deal::weights]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.weights_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F)
  (points : Slice Std.U8) (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => deal.weights_loop.body moulin_corefieldScalarInst
      nodes points iter1 weights1)
    (iter, weights)

/-- [moulin_majority::deal::weights]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.weights
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (own : Std.U8) (points : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let i ← lift (UScalar.hcast .I64 own)
  let t ← moulin_corefieldScalarInst.small i
  let v ← moulin_core.shamir.lagrange moulin_corefieldScalarInst nodes t
  let weights ← alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec F)) v
  let i1 := Slice.len points
  deal.weights_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } nodes points weights

/-- [moulin_majority::deal::streams]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.streams_loop.body
  (me : Std.Usize) («to» : Slice Std.Usize) (count : Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs1, starts))
  | some k =>
    let i ← Slice.index_usize «to» k
    let pairs2 ←
      alloc.vec.Vec.push pairs1 (Array.make 2#usize [ me, i ] : Array Std.Usize
        2#usize)
    let i1 ← first + k
    let i2 ← count * i1
    let starts1 ← alloc.vec.Vec.push starts i2
    ok (cont (iter1, pairs2, starts1))

/-- [moulin_majority::deal::streams]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.streams_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  («to» : Slice Std.Usize) (count : Std.Usize) (first : Std.Usize)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, pairs2, starts1) => deal.streams_loop.body me «to» count first
      iter1 pairs2 starts1)
    (iter, pairs1, starts)

/-- [moulin_majority::deal::streams]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.streams
  (me : Std.Usize) («to» : Slice Std.Usize) (count : Std.Usize)
  (first : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    Std.Usize))
  := do
  let i := Slice.len «to»
  deal.streams_loop { start := 0#usize, «end» := i } me «to» count first
    (alloc.vec.Vec.new (Array Std.Usize 2#usize)) (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::rows]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.rows
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : deal.Deal) (ch : channel.Channel) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let count ← deal.Deal.dealings moulin_corefieldScalarInst self ch.group
  let «name» ← deal.Deal.name self.kept
  let seeded ← deal.Deal.seeded self ch.group ch.me
  let sent ← deal.Deal.unseeded self ch.group ch.me
  let s := alloc.vec.Vec.deref seeded
  let (pairs1, starts) ← deal.streams ch.me s count 0#usize
  let i := alloc.vec.Vec.len seeded
  let i1 ← count * i
  let t ← moulin_corefieldScalarInst.ZERO
  let v ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t i1
  let fixed ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let s1 := alloc.vec.Vec.deref «name»
  let s2 := alloc.vec.Vec.deref pairs1
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) fixed
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s4 := alloc.vec.Vec.deref starts
  let s5 ←
    channel.Channel.draw moulin_corefieldScalarInst ch suite.POINT s1 s2 true
      count s3 s4
  let s6 := alloc.vec.Vec.deref seeded
  let v2 ← group.Group.points ch.group s6
  let s7 := alloc.vec.Vec.deref v2
  let nodes ← moulin_core.shamir.numbers moulin_corefieldScalarInst s7
  let v3 ← deal.Deal.receivers self ch.group
  let s8 := alloc.vec.Vec.deref v3
  let b ← channel.Channel.among ch s8
  let (fixed1, own) ←
    if b
    then
      do
      let own1 ← group.Group.point ch.group ch.me
      let v4 := deref_mut_back1 s5
      let fixed2 := deref_mut_back v4
      ok (fixed2, own1)
    else
      let v4 := deref_mut_back1 s5
      let fixed2 := deref_mut_back v4
      ok (fixed2, 0#u8)
  let s9 := alloc.vec.Vec.deref nodes
  let s10 := alloc.vec.Vec.deref sent
  let v4 ← group.Group.points ch.group s10
  let s11 := alloc.vec.Vec.deref v4
  let weights ← deal.weights moulin_corefieldScalarInst s9 own s11
  let s12 := alloc.vec.Vec.deref sent
  let (pairs2, starts1) ← deal.streams ch.me s12 count 1#usize
  let i2 := alloc.vec.Vec.len weights
  let i3 ← count * i2
  let t1 ← moulin_corefieldScalarInst.ZERO
  let v5 ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t1 i3
  let rows ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v5
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) fixed1
  let s13 := alloc.vec.Vec.deref v6
  let s14 := alloc.vec.Vec.deref weights
  let (v7, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows
  let (s15, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v7)
  let s16 ←
    moulin_core.shamir.mix moulin_corefieldScalarInst s13 count s14 s15
      (Array.make 2#usize [ 1#usize, count ])
  let s17 := alloc.vec.Vec.deref «name»
  let s18 := alloc.vec.Vec.deref pairs2
  let v8 := deref_mut_back3 s16
  let rows1 := deref_mut_back2 v8
  let (v9, deref_mut_back4) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows1
  let (s19, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v9)
  let s20 := alloc.vec.Vec.deref starts1
  let s21 ←
    channel.Channel.draw moulin_corefieldScalarInst ch suite.DEAL s17 s18 true
      count s19 s20
  let v10 := deref_mut_back5 s21
  ok (deref_mut_back4 v10)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::send]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.Deal.send_loop.body
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (a : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (entry : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some k =>
    let v ← moulin_core.pack.Vector.values a
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) entry
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
    let i ← a * k
    let i1 ← k + 1#usize
    let i2 ← a * i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v2 { start := i, «end» := i2 }
    let v3 ←
      moulin_core.pack.Vector.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar v v1 s
    let v4 ← moulin_core.pack.Vector.values_q b
    let entry1 := deref_mut_back v3
    let (v5, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) entry1
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q
    let i3 ← b * k
    let i4 ← k + 1#usize
    let i5 ← b * i4
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fq) v6 { start := i3, «end» := i5 }
    let v7 ←
      moulin_core.pack.Vector.write_values
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar v4 v5 s1
    let entry2 := deref_mut_back1 v7
    ok (cont (iter1, entry2))

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::send]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.Deal.send_loop
  (iter : core.ops.range.Range Std.Usize)
  (entry : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (a : Std.Usize) (b : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, entry1) => deal.Deal.send_loop.body p q a b iter1 entry1)
    (iter, entry)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::send]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.send
  (self : deal.Deal) (ch : channel.Channel) :
  Result (((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let entry ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let v ← group.Group.dealers ch.group
  let s := alloc.vec.Vec.deref v
  let b ← channel.Channel.among ch s
  if b
  then
    let p ←
      deal.Deal.rows moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self ch
    let q ←
      deal.Deal.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self ch
    let a ←
      deal.Deal.dealings moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self
        ch.group
    let b1 ←
      deal.Deal.dealings moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self
        ch.group
    let v1 ← deal.Deal.unseeded self ch.group ch.me
    let i := alloc.vec.Vec.len v1
    let i1 ← i + 1#usize
    let entry1 ←
      deal.Deal.send_loop { start := 1#usize, «end» := i1 } entry p q a b1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) p
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fp) v2 { «end» := a }
    let v3 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s1
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) q
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fq) v4 { «end» := b1 }
    let v5 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s3
    let s4 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
    ok ((s2, s4), entry1)
  else let p ← deal.none
       ok (p, entry)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::field]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.Deal.field_loop.body
  (self : deal.Deal) (group1 : group.Group) (dealers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (field : wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Field)
    wire.Field)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done field)
  | some d =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers d
    let v ← deal.Deal.unseeded self group1 i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers d
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) field.to i1
    let v1 := index_mut_back v
    ok (cont (iter1, { field with «to» := v1 }))

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::field]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.Deal.field_loop
  (iter : core.ops.range.Range Std.Usize) (self : deal.Deal)
  (group1 : group.Group) (dealers : alloc.vec.Vec Std.Usize)
  (field : wire.Field) :
  Result wire.Field
  := do
  loop
    (fun (iter1, field1) => deal.Deal.field_loop.body self group1 dealers iter1
      field1)
    (iter, field)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::field]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.field
  (self : deal.Deal) (group1 : group.Group) : Result wire.Field := do
  let i ←
    deal.Deal.dealings moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self
      group1
  let v ← moulin_core.pack.Vector.values i
  let i1 ←
    deal.Deal.dealings moulin_core.field.Fq.Insts.Moulin_coreFieldScalar self
      group1
  let v1 ← moulin_core.pack.Vector.values_q i1
  let dealers ← group.Group.dealers group1
  let s := alloc.vec.Vec.deref dealers
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  let field ← wire.Field.plain group1 wire.Route.Hand s s1
  let i2 := alloc.vec.Vec.len dealers
  deal.Deal.field_loop { start := 0#usize, «end» := i2 } self group1 dealers
    field

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::part]: loop body 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.deal.Deal.part_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (own : Slice F) (width : Std.Usize) (powers : alloc.vec.Vec F)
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
  | some n =>
    let i ← n % width
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) powers i
    let i1 ← n / width
    let t1 ← Slice.index_usize own i1
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t t1
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t2
    ok (cont (iter1, out1))

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::part]: loop 0:
    Source: 'moulin/majority/src/deal.rs' -/
@[rust_loop]
def _root_.moulin_majority.deal.Deal.part_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (own : Slice F) (width : Std.Usize)
  (powers : alloc.vec.Vec F)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => deal.Deal.part_loop.body moulin_corefieldScalarInst
      own width powers iter1 out1)
    (iter, out)

/-- [moulin_majority::deal::{moulin_majority::deal::Deal}::part]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.part
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : deal.Deal) (ch : channel.Channel) (own : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let v ← group.Group.dealers ch.group
  let i := alloc.vec.Vec.len v
  let width ← i - ch.group.f
  let i1 ← group.Group.point ch.group ch.me
  let i2 ← lift (UScalar.hcast .I64 i1)
  let t ← moulin_corefieldScalarInst.small i2
  let powers ← moulin_core.shamir.powers moulin_corefieldScalarInst t width
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new
      F)
  let i3 ← deal.Deal.count moulin_corefieldScalarInst self
  deal.Deal.part_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i3 } own width powers out

/-- [moulin_majority::deal::{impl core::clone::Clone for moulin_majority::deal::Deal}::clone]:
    Source: 'moulin/majority/src/deal.rs' -/
def _root_.moulin_majority.deal.Deal.Insts.CoreCloneClone.clone
  (self : deal.Deal) : Result deal.Deal := do
  ok self

/-- Trait implementation: [moulin_majority::deal::{impl core::clone::Clone for moulin_majority::deal::Deal}]
    Source: 'moulin/majority/src/deal.rs' -/
@[reducible]
def _root_.moulin_majority.deal.Deal.Insts.CoreCloneClone : core.clone.Clone deal.Deal := {
  clone := deal.Deal.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::deal::{impl core::marker::Copy for moulin_majority::deal::Deal}]
    Source: 'moulin/majority/src/deal.rs' -/
@[reducible]
def _root_.moulin_majority.deal.Deal.Insts.CoreMarkerCopy : core.marker.Copy deal.Deal := {
  cloneInst := deal.Deal.Insts.CoreCloneClone
}

end moulin_majority
