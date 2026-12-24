-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.EngineDeal
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Deals}::take_at]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Deals.take_at
  (self : dealt.Deals) (link1 : link.Link)
  (p : (((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
  (alloc.vec.Vec field.Fq))) × ((secret.Secret (alloc.vec.Vec field.Fp)) ×
  (secret.Secret (alloc.vec.Vec field.Fq)))))
  (received : link.received.Received) (room : Std.Usize) :
  Result dealt.Points
  := do
  let (plain, kept) := p
  let d ← Array.index_usize self 0#usize
  let p1 ← engine.deal.Deal.take_at d link1 plain received 0#usize room
  let d1 ← Array.index_usize self 1#usize
  let p2 ← engine.deal.Deal.take_at d1 link1 kept received 1#usize 0#usize
  let (plain1, plain_q) := p1
  let (kept1, kept_q) := p2
  ok { plain := plain1, plain_q, kept := kept1, kept_q }

/-- [moulin_majority_full::dealt::{impl core::default::Default for moulin_majority_full::dealt::Points}::default]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Points.Insts.CoreDefaultDefault.default : Result dealt.Points := do
  let s ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s1 ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes)
  let s2 ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s3 ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes)
  ok { plain := s, plain_q := s1, kept := s2, kept_q := s3 }

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Deals}::send]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Deals.send
  (self : dealt.Deals) (link1 : link.Link) :
  Result ((((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fq))) × ((secret.Secret (alloc.vec.Vec field.Fp)) ×
    (secret.Secret (alloc.vec.Vec field.Fq)))) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let d ← Array.index_usize self 0#usize
  let p ← engine.deal.Deal.send d link1
  let d1 ← Array.index_usize self 1#usize
  let p1 ← engine.deal.Deal.send d1 link1
  let (plain, first) := p
  let (kept, second) := p1
  let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 2#usize
  let data1 ← alloc.vec.Vec.push data first
  let data2 ← alloc.vec.Vec.push data1 second
  ok ((plain, kept), data2)

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Deals}::fields]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Deals.fields
  (self : dealt.Deals) (quorum1 : quorum.Quorum) :
  Result (alloc.vec.Vec wire.Field)
  := do
  let fields := alloc.vec.Vec.with_capacity wire.Field 2#usize
  let d ← Array.index_usize self 0#usize
  let f ← engine.deal.Deal.field d quorum1
  let fields1 ← alloc.vec.Vec.push fields f
  let d1 ← Array.index_usize self 1#usize
  let f1 ← engine.deal.Deal.field d1 quorum1
  alloc.vec.Vec.push fields1 f1

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Sizes}::followed]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Sizes.followed (self : dealt.Sizes) : Result program.Program := do
  let plain ← self.signs + self.masks
  let i ← plain + self.kept
  program.Program.public self.signs (Array.make 2#usize [ plain, self.kept ]) i

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Sizes}::program]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Sizes.program
  (self : dealt.Sizes) (points : dealt.Points) :
  Result (program.Program × dealt.Points)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) points.plain
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then let p ← dealt.Sizes.followed self
       ok (p, points)
  else
    let plain ← self.signs + self.masks
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) points.plain
    let i := alloc.vec.Vec.len v1
    let i1 ← i - plain
    let v2 := alloc.vec.Vec.with_capacity field.Fp i1
    let own ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) points.plain
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        field.Fp) v3 { start := plain }
    let own1 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        own s
    let (all, s1) := core.mem.replace points.plain own1
    let (v4, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) all
    let v5 ← alloc.vec.Vec.truncate Global v4 plain
    let all1 := deref_mut_back v5
    let v6 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) points.kept
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        field.Fp) v6 { «end» := self.kept }
    let all2 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        all1 s2
    let i2 ← plain + self.kept
    let p ←
      program.Program.new all2 self.signs
        (Array.make 2#usize [ plain, self.kept ]) i2
    ok (p, { points with plain := s1 })

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Sizes}::room]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Sizes.room (self : dealt.Sizes) : Result Std.Usize := do
  let i ← self.kept + 1#usize
  i + self.made

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Sizes}::deals]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Sizes.deals (self : dealt.Sizes) : Result dealt.Deals := do
  let i ← self.signs + self.masks
  let i1 ← engine.check.values self.products
  let i2 ← i + i1
  let i3 ← self.kept + 8#usize
  let i4 ← self.kept_q + 16#usize
  let d ←
    engine.deal.Deal.new false quorum.Side.Dealers
      (Array.make 2#usize [ i2, engine.check.PLAIN_Q ])
  let d1 ←
    engine.deal.Deal.new true quorum.Side.Old (Array.make 2#usize [ i3, i4 ])
  ok (Array.make 2#usize [ d, d1 ])

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Sizes}::batch]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Sizes.batch (attempts : Std.Usize) : Result dealt.Sizes := do
  let i ← 62716#usize * attempts
  let i1 ← 3981#usize * attempts
  let i2 ← 6130#usize * attempts
  let i3 ← i2 + 2816#usize
  let i4 ← 5632#usize * attempts
  let i5 ← 72329#usize * attempts
  let i6 ← 40000#usize * attempts
  ok
    {
      signs := i,
      masks := i1,
      kept := i3,
      kept_q := i4,
      products := i5,
      made := i6
    }

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Points}::plus]: loop body 0:
    Source: 'moulin/majority-full/src/dealt.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.dealt.Points.plus_loop.body
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (revealed : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ← i + k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i1
    let f1 ← Slice.index_usize revealed k
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let out1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes out f2
    ok (cont (iter1, out1))

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Points}::plus]: loop 0:
    Source: 'moulin/majority-full/src/dealt.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.dealt.Points.plus_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (revealed : Slice field.Fp) (out : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, out1) => dealt.Points.plus_loop.body s i revealed iter1 out1)
    (iter, out)

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Points}::plus]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Points.plus
  (self : dealt.Points) (masks : core.ops.range.Range Std.Usize)
  (revealed : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
  if masks.start <= masks.end
  then
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
    let i := alloc.vec.Vec.len v
    if masks.end <= i
    then
      let i1 ← masks.end - masks.start
      let i2 := Slice.len revealed
      let count ←
        if i1 < i2
        then masks.end - masks.start
        else ok (Slice.len revealed)
      let v1 := alloc.vec.Vec.with_capacity field.Fp count
      let out1 ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
      dealt.Points.plus_loop { start := 0#usize, «end» := count } self.kept
        masks.start revealed out1
    else ok out
  else ok out

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Points}::unmasked]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Points.unmasked
  (self : dealt.Points) (program1 : program.Program) (masked : program.Masked)
  :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let s ← program.Program.revealed program1 masked.revealed
  dealt.Points.plus self masked.masks s

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Deals}::resharing]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Deals.resharing
  (shares : Array Std.Usize 2#usize) : Result dealt.Deals := do
  let d ←
    engine.deal.Deal.new false quorum.Side.Dealers
      (Array.make 2#usize [ 32#usize, 64#usize ])
  let i ← Array.index_usize shares 0#usize
  let i1 ← i + 16#usize
  let i2 ← Array.index_usize shares 1#usize
  let i3 ← i2 + 32#usize
  let d1 ←
    engine.deal.Deal.new true quorum.Side.New (Array.make 2#usize [ i1, i3 ])
  ok (Array.make 2#usize [ d, d1 ])

/-- [moulin_majority_full::dealt::{moulin_majority_full::dealt::Sizes}::KEY]
    Source: 'moulin/majority-full/src/dealt.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.dealt.Sizes.KEY : dealt.Sizes :=
  {
    signs := 30984#usize,
    masks := 6151#usize,
    kept := 10147#usize,
    kept_q := 1301#usize,
    products := 44305#usize,
    made := 80000#usize
  }

/-- [moulin_majority_full::dealt::{impl core::clone::Clone for moulin_majority_full::dealt::Sizes}::clone]:
    Source: 'moulin/majority-full/src/dealt.rs' -/
def _root_.moulin_majority_full.dealt.Sizes.Insts.CoreCloneClone.clone
  (self : dealt.Sizes) : Result dealt.Sizes := do
  ok self

/-- Trait implementation: [moulin_majority_full::dealt::{impl core::clone::Clone for moulin_majority_full::dealt::Sizes}]
    Source: 'moulin/majority-full/src/dealt.rs' -/
@[reducible]
def _root_.moulin_majority_full.dealt.Sizes.Insts.CoreCloneClone : core.clone.Clone dealt.Sizes := {
  clone := dealt.Sizes.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::dealt::{impl core::marker::Copy for moulin_majority_full::dealt::Sizes}]
    Source: 'moulin/majority-full/src/dealt.rs' -/
@[reducible]
def _root_.moulin_majority_full.dealt.Sizes.Insts.CoreMarkerCopy : core.marker.Copy dealt.Sizes := {
  cloneInst := dealt.Sizes.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::dealt::{impl core::default::Default for moulin_majority_full::dealt::Points}]
    Source: 'moulin/majority-full/src/dealt.rs' -/
@[reducible]
def _root_.moulin_majority_full.dealt.Points.Insts.CoreDefaultDefault : core.default.Default dealt.Points
  := {
  default := dealt.Points.Insts.CoreDefaultDefault.default
}

end moulin_majority_full
