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
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Open
import Rust.MoulinMajority.Funs.Rounding
import Rust.MoulinMajority.Funs.Sign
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

/-- [moulin_majority::prepare::{impl core::default::Default for moulin_majority::prepare::Outputs}::default]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Outputs.Insts.CoreDefaultDefault.default
  : Result prepare.Outputs := do
  let s ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (Option prepare.Made)
  let p ←
    Pair.Insts.CoreDefaultDefault.default
      (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes))
      (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fq)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes))
  ok { mask := s, attempts := v, extra := p }

/-- [moulin_majority::prepare::seed_commitments]: loop body 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.prepare.seed_commitments_loop.body
  (seeds : Slice Std.U8) (nonce : Slice Std.U8) (number : Array Std.U8 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (commitments : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done commitments)
  | some c =>
    let i ← committee.KEY * c
    let i1 ← c + 1#usize
    let i2 ← committee.KEY * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i2 }
    let a ← rounding.seed_commitment s nonce number c
    let s1 ← lift (Array.to_slice a)
    let commitments1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes commitments s1
    ok (cont (iter1, commitments1))

/-- [moulin_majority::prepare::seed_commitments]: loop 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority.prepare.seed_commitments_loop
  (iter : core.ops.range.Range Std.Usize) (seeds : Slice Std.U8)
  (nonce : Slice Std.U8) (number : Array Std.U8 2#usize)
  (commitments : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, commitments1) => prepare.seed_commitments_loop.body seeds
      nonce number iter1 commitments1)
    (iter, commitments)

/-- [moulin_majority::prepare::seed_commitments]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.seed_commitments
  (seeds : Slice Std.U8) (nonce : Slice Std.U8) (number : Array Std.U8 2#usize)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let commitments ← channel.empty
  let i := Slice.len seeds
  let i1 ← i / committee.KEY
  prepare.seed_commitments_loop { start := 0#usize, «end» := i1 } seeds nonce
    number commitments

/-- [moulin_majority::prepare::committed_seeds]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.committed_seeds (task : committee.Task) : Result wire.Field := do
  let i ← rounding.candidates task
  let i1 ← channel.COMMITMENT * i
  let v ← moulin_core.pack.Vector.bytes i1
  let v1 ← group.Group.rounders task.group
  let s := alloc.vec.Vec.deref v1
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  wire.Field.plain task.group wire.Route.Tell s s1

/-- [moulin_majority::prepare::nonces]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.nonces (group1 : group.Group) : Result wire.Field := do
  let i ← group.Group.size group1
  let v ← group.span 0#usize i
  let s := alloc.vec.Vec.deref v
  let v1 ← moulin_core.pack.Vector.bytes committee.KEY
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
  wire.Field.plain group1 wire.Route.List s s1

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::new]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.new
  {P : Type} (ProgramInst : prepare.Program P) (task : committee.Task)
  (ch : channel.Channel) (key1 : moulin_core.fips.PublicKey)
  (nonce : Slice Std.U8)
  (seeds : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((prepare.Prepare P) × (alloc.vec.Vec Std.U8))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) seeds
  let s := alloc.vec.Vec.deref v
  let a ← group.Group.number task.group ch.me
  let commitments ← prepare.seed_commitments s nonce a
  let f ← prepare.nonces task.group
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 nonce
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let (fields, entries) ← channel.single f s1
  let t ← ProgramInst.new task
  let share ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let share_q ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let dithers ← rounding.Dithers.new task ch.session
  let a1 ← rounding.Audit.Insts.CoreDefaultDefault.default
  let late ← channel.empty
  let draw ← channel.empty
  let (fields1, entries1, b, late1) ←
    if task.sealed
    then ok (fields, entries, true, commitments)
    else
      do
      let f1 ← prepare.committed_seeds task
      let fields2 ← alloc.vec.Vec.push fields f1
      let entries2 ← alloc.vec.Vec.push entries commitments
      ok (fields2, entries2, false, late)
  let (message, c) ← channel.Channel.send ch (fields1, entries1)
  ok
    ({
       early :=
         {
           ch := c,
           task := { task with sealed := b },
           params := task.params,
           seeds,
           dithers,
           audit := a1
         },
       key := key1,
       share,
       share_q,
       late := late1,
       draw,
       stage := (prepare.Stage.Early t)
     }, message)

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::follow]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.follow
  {P : Type} (ProgramInst : prepare.Program P) (task : committee.Task)
  (key1 : moulin_core.fips.PublicKey) :
  Result (prepare.Prepare P)
  := do
  let t ← committee.Task.Insts.CoreCloneClone.clone task
  let g ← group.Group.Insts.CoreCloneClone.clone task.group
  let c ← channel.Channel.follower g
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone key1
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let (p, _) ← prepare.Prepare.new ProgramInst t c pk s s1
  ok p

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::early]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.impl.early
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P) :
  Result prepare.Early
  := do
  ok self.early

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::attempt]: loop body 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.prepare.Prepare.attempt_loop.body
  (more : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) more
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v1 k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let v2 := index_mut_back f2
    ok (cont (iter1, v2))

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::attempt]: loop 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority.prepare.Prepare.attempt_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq)
  (more : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, v1) => prepare.Prepare.attempt_loop.body more iter1 v1)
    (iter, v)

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::attempt]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.attempt
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (made : prepare.Made) :
  Result sign.Attempt
  := do
  let i ← moulin_core.fips.LEN_L
  let «public» ←
    alloc.vec.from_elem moulin_core.field.Fq.Insts.CoreCloneClone
      moulin_core.field.Fq.ZERO i
  let b ← alloc.vec.Vec.is_empty Global made.told
  if b
  then
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) made.nonce
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← moulin_core.ntt.forward_each s
    let v1 := deref_mut_back1 s1
    let s2 := deref_mut_back v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) made.correlation
    let s3 := alloc.vec.Vec.deref v2
    let s4 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s2 s3
    ok
      {
        image := made.image,
        «public»,
        statistic := s4,
        coin := made.coin,
        mask := made.mask_q
      }
  else
    let s := alloc.vec.Vec.deref made.told
    let a := Array.repeat 2816#usize 0#i64
    let s1 ← lift (Array.to_slice a)
    let y ← rounding.rounded self.early.params s s1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y
    let s2 := alloc.vec.Vec.deref v
    let more ← sign.image self.key s2
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) more
    let i1 := alloc.vec.Vec.len v1
    let v2 ←
      prepare.Prepare.attempt_loop { start := 0#usize, «end» := i1 } 
        made.image more
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y
    let i2 ← moulin_core.fips.LEN_L
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fq) v3 { «end» := i2 }
    let public1 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s3
    let (v4, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) made.nonce
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let s5 ← moulin_core.ntt.forward_each s4
    let v5 := deref_mut_back1 s5
    let s6 := deref_mut_back v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) made.correlation
    let s7 := alloc.vec.Vec.deref v6
    let s8 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s6 s7
    ok
      {
        image := v2,
        «public» := public1,
        statistic := s8,
        coin := made.coin,
        mask := made.mask_q
      }

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::ready]: loop body 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.prepare.Prepare.ready_loop.body
  {P : Type} (ProgramInst : prepare.Program P) (c : channel.Channel)
  (t : committee.Task) (params : moulin_core.params.Params)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (d : rounding.Dithers)
  (a : rounding.Audit) (pk : moulin_core.fips.PublicKey)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (s5 : prepare.Stage P) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option prepare.Made))
  (attempts : alloc.vec.Vec (Option sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option prepare.Made)) × (alloc.vec.Vec (Option sign.Attempt)))
    (alloc.vec.Vec (Option sign.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempts)
  | some i =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        prepare.Made)) v i
    let (o2, o3) := core.option.Option.take o1
    match o2 with
    | none =>
      let attempts1 ← alloc.vec.Vec.push attempts none
      let v1 := index_mut_back o3
      ok (cont (iter1, v1, attempts1))
    | some made =>
      let a1 ←
        prepare.Prepare.attempt ProgramInst
          {
            early :=
              {
                ch := c,
                task := t,
                params,
                seeds := s,
                dithers := d,
                audit := a
              },
            key := pk,
            share := s1,
            share_q := s2,
            late := s3,
            draw := s4,
            stage := s5
          } made
      let attempts1 ← alloc.vec.Vec.push attempts (some a1)
      let v1 := index_mut_back o3
      ok (cont (iter1, v1, attempts1))

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::ready]: loop 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority.prepare.Prepare.ready_loop
  {P : Type} (ProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (c : channel.Channel)
  (t : committee.Task) (params : moulin_core.params.Params)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (d : rounding.Dithers)
  (a : rounding.Audit) (pk : moulin_core.fips.PublicKey)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (s5 : prepare.Stage P) (v : alloc.vec.Vec (Option prepare.Made))
  (attempts : alloc.vec.Vec (Option sign.Attempt)) :
  Result (alloc.vec.Vec (Option sign.Attempt))
  := do
  loop
    (fun (iter1, v1, attempts1) => prepare.Prepare.ready_loop.body ProgramInst
      c t params s d a pk s1 s2 s3 s4 s5 iter1 v1 attempts1)
    (iter, v, attempts)

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::ready]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.ready
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (outputs : prepare.Outputs) (landed : wire.Landed) :
  Result ((core.result.Result sign.Batch Abort) × (prepare.Prepare P))
  := do
  let r ←
    open.gathered moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      self.early.ch landed moulin_core.dist.COORDINATES
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
    let s1 ← moulin_core.ntt.forward_each s
    let i := alloc.vec.Vec.len outputs.attempts
    let val1 := deref_mut_back s1
    let attempts ←
      prepare.Prepare.ready_loop ProgramInst { start := 0#usize, «end» := i }
        self.early.ch self.early.task self.early.params self.early.seeds
        self.early.dithers self.early.audit self.key self.share self.share_q
        self.late self.draw self.stage outputs.attempts (alloc.vec.Vec.new
        (Option sign.Attempt))
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.share
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.share
    let i1 := alloc.vec.Vec.len v1
    let i2 ←
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1
        moulin_core.dist.COORDINATES
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v { start := i2 }
    let v2 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
    let gram ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let (s11, s3) ←
      core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fq)
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)) self.share_q
    let ch ← channel.Channel.rest self.early.ch
    let m ← moulin_core.fips.PublicKey.impl.matrix self.key
    let table ← moulin_core.pick.OffsetTable.new m
    let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone self.key
    ok (core.result.Result.Ok
      {
        ch,
        key := pk,
        table,
        params := self.early.params,
        difference := val1,
        gram,
        s1 := s11,
        attempts,
        extra := outputs.extra
      }, { self with share_q := s3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        sign.Batch (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::load]: loop body 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.prepare.Prepare.load_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (points : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v k
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 k
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 k
    let v3 := index_mut_back f2
    let points1 := deref_mut_back v3
    ok (cont (iter1, points1))

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::load]: loop 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority.prepare.Prepare.load_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (points : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, points1) => prepare.Prepare.load_loop.body s iter1 points1)
    (iter, points)

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::load]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.load
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (outputs : prepare.Outputs) :
  Result ((alloc.vec.Vec Std.U8) × (prepare.Prepare P))
  := do
  let c ← channel.Channel.narrow self.early.ch
  let (points, s) ←
    core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault moulin_core.field.Fp)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) outputs.mask
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points
  let i := alloc.vec.Vec.len v
  let points1 ←
    prepare.Prepare.load_loop { start := 0#usize, «end» := i } self.share
      points
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 111#u8, 97#u8, 100#u8 ]))
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) points1
  let s2 := alloc.vec.Vec.deref v1
  let (message, own) ←
    open.spread moulin_core.field.Fp.Insts.Moulin_coreFieldScalar c s1 s2
      moulin_core.dist.COORDINATES
  let (v2, c1) ← channel.Channel.send c message
  ok (v2,
    {
      self
        with
        early := { self.early with ch := c1 },
        stage := (prepare.Stage.Spread { outputs with mask := s } own)
    })

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::commit]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.commit
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (outputs : prepare.Outputs) :
  Result ((Step (Option sign.Batch)) × (prepare.Prepare P))
  := do
  let c ← channel.Channel.erase_session_keys self.early.ch
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 108#u8, 111#u8, 99#u8, 107#u8, 101#u8, 100#u8 ]))
  let s2 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
  let f ← wire.Field.echo c.group s1 s2
  let s3 ← channel.empty
  let p ← channel.single f s3
  let (message, c1) ← channel.Channel.send c p
  let b ← channel.Channel.is_party c1
  if b
  then
    let s4 := alloc.vec.Vec.deref c1.group.holders
    let i ← group.position s4 c1.me
    let i1 := alloc.vec.Vec.len c1.group.holders
    if i = i1
    then
      ok (Step.Done none message,
        { self with early := { self.early with ch := c1, seeds := s } })
    else
      ok (Step.Send message,
        {
          self
            with
            early := { self.early with ch := c1, seeds := s },
            stage := (prepare.Stage.Committed outputs)
        })
  else
    ok (Step.Send message,
      {
        self
          with
          early := { self.early with ch := c1, seeds := s },
          stage := (prepare.Stage.Committed outputs)
      })

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::send]: loop body 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.prepare.Prepare.send_loop.body
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (field : wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Field)
    wire.Field)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done field)
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.pack.Vector)) field.entry i
    let v1 ← group.Group.partners g i
    let i1 := alloc.vec.Vec.len v1
    let i2 ← channel.COMMITMENT * i1
    let v2 ← moulin_core.pack.Vector.bytes i2
    let v3 ← alloc.vec.Vec.push v v2
    let v4 := index_mut_back v3
    ok (cont (iter1, { field with entry := v4 }))

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::send]: loop 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority.prepare.Prepare.send_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (field : wire.Field) :
  Result wire.Field
  := do
  loop
    (fun (iter1, field1) => prepare.Prepare.send_loop.body g iter1 field1)
    (iter, field)

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::send]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.send
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (p : ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
  (alloc.vec.Vec Std.U8))))) :
  Result ((alloc.vec.Vec Std.U8) × (prepare.Prepare P))
  := do
  let (fields, entries) := p
  if self.early.ch.round = 2#usize
  then
    let (b, s, fields1, entries1) ←
      if self.early.task.sealed
      then
        do
        let f ← prepare.committed_seeds self.early.task
        let fields2 ← alloc.vec.Vec.push fields f
        let (s1, s2) ←
          core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
            (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes)) self.late
        let entries2 ← alloc.vec.Vec.push entries s1
        ok (true, s2, fields2, entries2)
      else ok (false, self.late, fields, entries)
    let v ← group.Group.olds self.early.ch.group
    let s1 := alloc.vec.Vec.deref v
    let s2 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
    let field ← wire.Field.plain self.early.ch.group wire.Route.Tell s1 s2
    let i ← group.Group.size self.early.ch.group
    let field1 ←
      prepare.Prepare.send_loop { start := 0#usize, «end» := i }
        self.early.ch.group field
    let keys ← channel.Channel.impl.session_keys self.early.ch
    let fields2 ← alloc.vec.Vec.push fields1 field1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) keys
    let b1 ← alloc.vec.Vec.is_empty Global v1
    if b1
    then
      let s3 ← channel.empty
      let entries2 ← alloc.vec.Vec.push entries1 s3
      let s4 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
      let v2 ← moulin_core.pack.Vector.bytes 64#usize
      let s5 ← lift (Array.to_slice (Array.make 1#usize [ v2 ]))
      let f ← wire.Field.plain self.early.ch.group wire.Route.Word s4 s5
      let fields3 ← alloc.vec.Vec.push fields2 f
      let s6 ← channel.empty
      let entries3 ← alloc.vec.Vec.push entries2 s6
      let (v3, c) ← channel.Channel.send self.early.ch (fields3, entries3)
      ok (v3,
        {
          self
            with
            early :=
              {
                self.early
                  with
                  ch := c, task := { self.early.task with sealed := b }
              },
            late := s
        })
    else
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys
      let s3 := alloc.vec.Vec.deref v2
      let v3 ←
        channel.key_commitments self.early.ch.group self.early.ch.session
          self.early.ch.me s3
      let s4 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v3
      let entries2 ← alloc.vec.Vec.push entries1 s4
      let s5 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
      let v4 ← moulin_core.pack.Vector.bytes 64#usize
      let s6 ← lift (Array.to_slice (Array.make 1#usize [ v4 ]))
      let f ← wire.Field.plain self.early.ch.group wire.Route.Word s5 s6
      let fields3 ← alloc.vec.Vec.push fields2 f
      let s7 ← channel.empty
      let entries3 ← alloc.vec.Vec.push entries2 s7
      let (v5, c) ← channel.Channel.send self.early.ch (fields3, entries3)
      ok (v5,
        {
          self
            with
            early :=
              {
                self.early
                  with
                  ch := c, task := { self.early.task with sealed := b }
              },
            late := s
        })
  else
    let (v, c) ← channel.Channel.send self.early.ch p
    ok (v, { self with early := { self.early with ch := c } })

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::draw_seeds]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.draw_seeds
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P) :
  Result (prepare.Prepare P)
  := do
  let (draw, s) ←
    core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes)) self.draw
  let number ← group.Group.number self.early.ch.group self.early.ch.me
  let v ← group.Group.rounders self.early.ch.group
  let s1 := alloc.vec.Vec.deref v
  let rounds ← channel.Channel.among self.early.ch s1
  let i ←
    if rounds
    then do
         let i1 ← rounding.candidates self.early.task
         committee.KEY * i1
    else ok 0#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) draw
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v2 { start := committee.KEY }
  let s4 ← lift (Array.to_slice self.early.ch.view)
  let s5 ← lift (Array.to_slice number)
  let s6 ← lift (Array.to_slice (Array.make 2#usize [ s4, s5 ]))
  let s7 ← moulin_core.hash.prf s3 suite.SEALED_SEED s6
  let (v3, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s2
  let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (_, s9) ← moulin_core.hash.Stream.fill s7 s8
  let v4 := deref_mut_back1 s9
  let s10 := deref_mut_back v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s10
  let s11 := alloc.vec.Vec.deref v5
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) draw
  let s12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      v6 { «end» := committee.KEY }
  let s13 ← prepare.seed_commitments s11 s12 number
  ok
    {
      self
        with
        early := { self.early with seeds := s10 }, late := s13, draw := s
    }

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::land]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.land
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result wire.Landed Abort) × (prepare.Prepare P))
  := do
  if self.early.ch.round = 1#usize
  then
    let (r, c) ← channel.Channel.open self.early.ch self.early.task incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := alloc.vec.Vec.len val.fields
      let i1 ← i - 1#usize
      let last ← wire.Cut.at val.common i1
      if c.round = 2#usize
      then
        let c1 ← channel.Channel.derive_session_keys c
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) self.draw
        let b ← alloc.vec.Vec.is_empty Global v
        if b
        then
          ok (core.result.Result.Ok val,
            {
              self
                with
                early :=
                  {
                    self.early
                      with
                      ch := c1,
                      dithers :=
                        { self.early.dithers with session := c1.session }
                  }
            })
        else
          let self1 ←
            prepare.Prepare.draw_seeds ProgramInst
              {
                self
                  with
                  early :=
                    {
                      self.early
                        with
                        ch := c1,
                        dithers :=
                          { self.early.dithers with session := c1.session }
                    }
              }
          ok (core.result.Result.Ok val, self1)
      else
        if c.round = 3#usize
        then
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 last
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) self.draw
          let b ← alloc.vec.Vec.is_empty Global v1
          if b
          then
            ok (core.result.Result.Ok val,
              {
                self
                  with
                  early :=
                    {
                      self.early
                        with
                        ch := c,
                        dithers := { self.early.dithers with salt := v }
                    }
              })
          else
            let self1 ←
              prepare.Prepare.draw_seeds ProgramInst
                {
                  self
                    with
                    early :=
                      {
                        self.early
                          with
                          ch := c,
                          dithers := { self.early.dithers with salt := v }
                      }
                }
            ok (core.result.Result.Ok val, self1)
        else
          if c.round = 4#usize
          then
            let o ← rounding.Audit.draw self.early.task c.session last
            match o with
            | none =>
              ok (core.result.Result.Err Abort.Spent,
                { self with early := { self.early with ch := c } })
            | some audit =>
              let v ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) self.draw
              let b ← alloc.vec.Vec.is_empty Global v
              if b
              then
                ok (core.result.Result.Ok val,
                  { self with early := { self.early with ch := c, audit } })
              else
                let self1 ←
                  prepare.Prepare.draw_seeds ProgramInst
                    { self with early := { self.early with ch := c, audit } }
                ok (core.result.Result.Ok val, self1)
          else
            let v ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) self.draw
            let b ← alloc.vec.Vec.is_empty Global v
            if b
            then
              ok (core.result.Result.Ok val,
                { self with early := { self.early with ch := c } })
            else
              let self1 ←
                prepare.Prepare.draw_seeds ProgramInst
                  { self with early := { self.early with ch := c } }
              ok (core.result.Result.Ok val, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          wire.Landed (core.convert.FromSame Abort) residual
      ok (r1, { self with early := { self.early with ch := c } })
  else
    let (r, c) ← channel.Channel.take self.early.ch incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := alloc.vec.Vec.len val.fields
      let i1 ← i - 1#usize
      let last ← wire.Cut.at val.common i1
      if c.round = 2#usize
      then
        let c1 ← channel.Channel.derive_session_keys c
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) self.draw
        let b ← alloc.vec.Vec.is_empty Global v
        if b
        then
          ok (core.result.Result.Ok val,
            {
              self
                with
                early :=
                  {
                    self.early
                      with
                      ch := c1,
                      dithers :=
                        { self.early.dithers with session := c1.session }
                  }
            })
        else
          let self1 ←
            prepare.Prepare.draw_seeds ProgramInst
              {
                self
                  with
                  early :=
                    {
                      self.early
                        with
                        ch := c1,
                        dithers :=
                          { self.early.dithers with session := c1.session }
                    }
              }
          ok (core.result.Result.Ok val, self1)
      else
        if c.round = 3#usize
        then
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 last
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) self.draw
          let b ← alloc.vec.Vec.is_empty Global v1
          if b
          then
            ok (core.result.Result.Ok val,
              {
                self
                  with
                  early :=
                    {
                      self.early
                        with
                        ch := c,
                        dithers := { self.early.dithers with salt := v }
                    }
              })
          else
            let self1 ←
              prepare.Prepare.draw_seeds ProgramInst
                {
                  self
                    with
                    early :=
                      {
                        self.early
                          with
                          ch := c,
                          dithers := { self.early.dithers with salt := v }
                      }
                }
            ok (core.result.Result.Ok val, self1)
        else
          if c.round = 4#usize
          then
            let o ← rounding.Audit.draw self.early.task c.session last
            match o with
            | none =>
              ok (core.result.Result.Err Abort.Spent,
                { self with early := { self.early with ch := c } })
            | some audit =>
              let v ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) self.draw
              let b ← alloc.vec.Vec.is_empty Global v
              if b
              then
                ok (core.result.Result.Ok val,
                  { self with early := { self.early with ch := c, audit } })
              else
                let self1 ←
                  prepare.Prepare.draw_seeds ProgramInst
                    { self with early := { self.early with ch := c, audit } }
                ok (core.result.Result.Ok val, self1)
          else
            let v ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) self.draw
            let b ← alloc.vec.Vec.is_empty Global v
            if b
            then
              ok (core.result.Result.Ok val,
                { self with early := { self.early with ch := c } })
            else
              let self1 ←
                prepare.Prepare.draw_seeds ProgramInst
                  { self with early := { self.early with ch := c } }
              ok (core.result.Result.Ok val, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          wire.Landed (core.convert.FromSame Abort) residual
      ok (r1, { self with early := { self.early with ch := c } })

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::step]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.step
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step (Option sign.Batch)) Abort) ×
    (prepare.Prepare P))
  := do
  let (s, s1) := core.mem.replace self.stage prepare.Stage.Ended
  match s with
  | prepare.Stage.Early program =>
    let (r, self1) ←
      prepare.Prepare.land ProgramInst { self with stage := s1 } incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, program1) ← ProgramInst.step program self1.early val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none =>
          let o ← ProgramInst.outputs program1
          let (s2, self2) ← prepare.Prepare.commit ProgramInst self1 o
          ok (core.result.Result.Ok s2, self2)
        | some message =>
          let (v, self2) ←
            prepare.Prepare.send ProgramInst
              { self1 with stage := (prepare.Stage.Early program1) } message
          ok (core.result.Result.Ok (Step.Send v), self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
      ok (r1, self1)
  | prepare.Stage.Committed outputs =>
    let (r, c) ← channel.Channel.take self.early.ch incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (v, self1) ←
        prepare.Prepare.load ProgramInst
          { self with early := { self.early with ch := c }, stage := s1 }
          outputs
      ok (core.result.Result.Ok (Step.Send v), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
      ok (r1, { self with early := { self.early with ch := c }, stage := s1 })
  | prepare.Stage.Spread outputs own =>
    let (r, ch) ← channel.Channel.take self.early.ch incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) own
      let s2 := alloc.vec.Vec.deref v
      let r1 ←
        open.own_symbols moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch
          val s2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s3 ←
          lift (Array.to_slice
            (Array.make 6#usize [
              108#u8, 111#u8, 97#u8, 100#u8, 101#u8, 100#u8
              ]))
        let v1 ←
          open.symbol_form moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
            ch.group moulin_core.dist.COORDINATES
        let s4 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
        let field ← wire.Field.echo ch.group s3 s4
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val1
        let s5 := alloc.vec.Vec.deref v2
        let s6 ←
          channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5
        let p ← channel.single field s6
        let (v3, c) ← channel.Channel.send ch p
        ok (core.result.Result.Ok (Step.Send v3),
          {
            self
              with
              early := { self.early with ch := c },
              stage := (prepare.Stage.Listed outputs)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
        ok (r2, { self with early := { self.early with ch }, stage := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
      ok (r1, { self with early := { self.early with ch }, stage := s1 })
  | prepare.Stage.Listed outputs =>
    let (r, c) ← channel.Channel.take self.early.ch incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, self1) ←
        prepare.Prepare.ready ProgramInst
          { self with early := { self.early with ch := c }, stage := s1 }
          outputs val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (Step.Done (some val1) (alloc.vec.Vec.new
          Std.U8)), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
      ok (r1, { self with early := { self.early with ch := c }, stage := s1 })
  | prepare.Stage.Ended =>
    ok (core.result.Result.Err Abort.OutOfTurn, { self with stage := s1 })

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::round]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.round
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step (Option sign.Batch)) Abort) ×
    (prepare.Prepare P))
  := do
  let (step, self1) ← prepare.Prepare.step ProgramInst self incoming
  let (s, b) ←
    match self1.stage with
    | prepare.Stage.Early _ => ok (self1.stage, false)
    | prepare.Stage.Committed _ => ok (self1.stage, false)
    | prepare.Stage.Spread _ _ => ok (self1.stage, false)
    | prepare.Stage.Listed _ => ok (self1.stage, false)
    | prepare.Stage.Ended => ok (prepare.Stage.Ended, true)
  if b
  then
    let c ← channel.Channel.erase_session_keys self1.early.ch
    let s1 ← channel.empty
    let s2 ← channel.empty
    let s3 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fp)
    let s4 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fq)
    ok (step,
      {
        self1
          with
          early := { self1.early with ch := c, seeds := s1 },
          share := s3,
          share_q := s4,
          draw := s2,
          stage := s
      })
  else ok (step, { self1 with stage := s })

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::is_early]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.is_early
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P) :
  Result Bool
  := do
  match self.stage with
  | prepare.Stage.Early _ => ok true
  | prepare.Stage.Committed _ => ok false
  | prepare.Stage.Spread _ _ => ok false
  | prepare.Stage.Listed _ => ok false
  | prepare.Stage.Ended => ok false

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::replay]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.replay
  {P : Type} (ProgramInst : prepare.Program P) (task : committee.Task)
  (key1 : moulin_core.fips.PublicKey) (place : Std.Usize)
  (nonce : Slice Std.U8) (seeds : Slice Std.U8) (keys : Slice Std.U8) :
  Result (prepare.Prepare P)
  := do
  let g ← group.Group.Insts.CoreCloneClone.clone task.group
  let ch ← channel.Channel.replay g place keys
  let t ← committee.Task.Insts.CoreCloneClone.clone task
  let pk ← moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone key1
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 seeds
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let (p, _) ← prepare.Prepare.new ProgramInst t ch pk nonce s
  ok p

/-- Trait implementation: [moulin_majority::prepare::{impl core::default::Default for moulin_majority::prepare::Outputs}]
    Source: 'moulin/majority/src/prepare.rs' -/
@[reducible]
def _root_.moulin_majority.prepare.Outputs.Insts.CoreDefaultDefault : core.default.Default
  prepare.Outputs := {
  default := prepare.Outputs.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::prepare::placed]: loop body 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.prepare.placed_loop.body
  (share : committee.Share) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i2 - 1#usize
    let «at» ← committee.KEY * i3
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) keys
    let i4 ← committee.KEY * i
    let i5 ← i + 1#usize
    let i6 ← committee.KEY * i5
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v1 { start := i4, «end» := i6 }
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) share.pair_keys
    let i7 ← «at» + committee.KEY
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v2 { start := «at», «end» := i7 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v3 := index_mut_back s2
    let keys1 := deref_mut_back v3
    ok (cont (iter1, keys1))

/-- [moulin_majority::prepare::placed]: loop 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority.prepare.placed_loop
  (iter : core.ops.range.Range Std.Usize) (share : committee.Share)
  (v : alloc.vec.Vec Std.U8)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => prepare.placed_loop.body share v iter1 keys1)
    (iter, keys)

/-- [moulin_majority::prepare::placed]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.placed
  (share : committee.Share) (group1 : group.Group) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i ← group.Group.size group1
  let i1 ← committee.KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := alloc.vec.Vec.len group1.old
  prepare.placed_loop { start := 0#usize, «end» := i2 } share group1.old keys

/-- [moulin_majority::prepare::place_of]: loop body 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.prepare.place_of_loop.body
  (v : alloc.vec.Vec Std.U8) (index : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    if i1 = index
    then ok (cont (iter1, i))
    else ok (cont (iter1, place))

/-- [moulin_majority::prepare::place_of]: loop 0:
    Source: 'moulin/majority/src/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority.prepare.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (index : Std.U8) (place : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, place1) => prepare.place_of_loop.body v index iter1 place1)
    (iter, place)

/-- [moulin_majority::prepare::place_of]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.place_of
  (group1 : group.Group) (index : Std.U8) : Result Std.Usize := do
  let place := alloc.vec.Vec.len group1.old
  let i := alloc.vec.Vec.len group1.old
  prepare.place_of_loop { start := 0#usize, «end» := i } group1.old index place

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::start_on]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.start_on
  {P : Type} (ProgramInst : prepare.Program P) (share : committee.Share)
  (task : committee.Task) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((prepare.Prepare P) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let me ← prepare.place_of task.group share.index
  let i ← group.Group.size task.group
  let b ← if me < i
          then committee.Task.suits task share.public
          else ok false
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← group.Group.rounders task.group
    let s := alloc.vec.Vec.deref v
    let b1 ← group.has s me
    let count ← if b1
                then rounding.candidates task
                else ok 0#usize
    let stream ← channel.source seed suite.FOR_BATCH
    let i1 ← committee.KEY * count
    let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
    let seeds ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v1
    let (nonce, stream1) ← moulin_core.hash.Stream.bytes 64#usize stream
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) seeds
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (_, s2) ← moulin_core.hash.Stream.fill stream1 s1
    let g ← group.Group.Insts.CoreCloneClone.clone task.group
    let s3 ← prepare.placed share task.group
    let ch ← channel.Channel.new g me s3
    let pk ←
      moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone share.public.key
    let s4 ← lift (Array.to_slice nonce)
    let v3 := deref_mut_back1 s2
    let seeds1 := deref_mut_back v3
    let (party, message) ← prepare.Prepare.new ProgramInst task ch pk s4 seeds1
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share.mod_p
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fp) v4 { «end» := committee.SHARE }
    let v5 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5
    let s6 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) share.mod_q
    let i2 ← moulin_core.fips.LEN_L
    let s7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fq) v6 { «end» := i2 }
    let v7 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s7
    let s8 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v7
    ok (core.result.Result.Ok ({ party with share := s6, share_q := s8 },
      message))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((prepare.Prepare P) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::channel]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.channel
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P) :
  Result (channel.Channel × (channel.Channel → prepare.Prepare P))
  := do
  let back := fun c => { self with early := { self.early with ch := c } }
  ok (self.early.ch, back)

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::disclose]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.disclose
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← prepare.Prepare.is_early ProgramInst self
  if b
  then
    if self.early.ch.round < 2#usize
    then ok none
    else
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) self.early.seeds
      let s := alloc.vec.Vec.deref v
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let shown ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v1
      let s1 ← channel.Channel.impl.session_keys self.early.ch
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) s1
      let s2 := alloc.vec.Vec.deref v2
      let shown1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          U8.Insts.ZeroizeDefaultIsZeroes shown s2
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) shown1
      let s3 := alloc.vec.Vec.deref v3
      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      ok (some v4)
  else ok none

end moulin_majority
