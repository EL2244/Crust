-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinCore.Models.Hash
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Coins
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Deal
import Rust.MoulinMajority.Funs.Engine
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Key
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.Open
import Rust.MoulinMajority.Funs.Pairs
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

/-- [moulin_majority::keygen::secret]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.secret
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec T))
  := do
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new T)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::new]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.new
  (committee1 : committee.Committee) (ch : channel.Channel)
  (greeting : pairs.Greeting)
  (first : ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
  (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))) :
  Result (keygen.KeyGen × (alloc.vec.Vec Std.U8))
  := do
  let (message, ch1) ← channel.Channel.send ch first
  let task ← committee.Task.keygen committee1
  let committee2 ← committee.Committee.Insts.CoreCloneClone.clone committee1
  let f ← committee.Committee.impl.form committee2
  let a ← Array.index_usize f.key_extra 0#usize
  let sizes ← key.SIZES
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize a 1#usize
  let s ← key.SIZES
  let i ← Array.index_usize s.kept 0#usize
  let i1 ← i + x
  let s1 ← key.SIZES
  let i2 ← Array.index_usize s1.kept 1#usize
  let i3 ← i2 + y
  let engine1 ←
    engine.Engine.new { sizes with kept := (Array.make 2#usize [ i1, i3 ]) }
  let program ← key.Program.Insts.CoreDefaultDefault.default
  let tied ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let gram ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let bits ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let masks ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let masks_q ← keygen.secret moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes
  let own ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let opened ← key.Opened.Insts.CoreDefaultDefault.default
  let p ← deal.none
  let p1 ← deal.none
  ok
    ({
       ch := ch1,
       task,
       committee := committee2,
       greeting,
       engine := engine1,
       program,
       opened,
       tied,
       gram,
       bits,
       masks,
       masks_q,
       extra := p,
       more := p1,
       sums :=
         (alloc.vec.Vec.new
           moulin_core.field.Fp,
           alloc.vec.Vec.new
           moulin_core.field.Fq),
       matrix := none,
       weights := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       own
     }, message)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::follow]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.follow
  (committee1 : committee.Committee) : Result keygen.KeyGen := do
  let t ← committee.Task.keygen committee1
  let s ← channel.empty
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let first ← pairs.Greeting.fields t.group s s1
  let c ← channel.Channel.follower t.group
  let g ← pairs.Greeting.Insts.CoreDefaultDefault.default
  let (kg, _) ← keygen.KeyGen.new committee1 c g first
  ok kg

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::land]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.land
  (self : keygen.KeyGen) (incoming : Slice Std.U8) :
  Result ((core.result.Result wire.Landed Abort) × keygen.KeyGen)
  := do
  if self.ch.round = 1#usize
  then
    let (r, c) ← channel.Channel.open self.ch self.task incoming
    ok (r, { self with ch := c })
  else
    let (r, c) ← channel.Channel.take self.ch incoming
    ok (r, { self with ch := c })

/-- [moulin_majority::keygen::narrow]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.narrow
  (x : moulin_core.field.Fp) : Result moulin_core.field.Fq := do
  let i ← moulin_core.field.Fp.centred x
  moulin_core.field.Fq.from_i64 i

/-- [moulin_majority::keygen::rows]: loop body 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.rows_loop0_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Slice (alloc.vec.Vec Std.U8)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (small : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some i =>
    let v ← Slice.index_usize weights l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← i2 - 128#i64
    let t ← moulin_corefieldScalarInst.small i3
    let small1 ← alloc.vec.Vec.push small t
    ok (cont (iter1, small1))

/-- [moulin_majority::keygen::rows]: loop 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.rows_loop0_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (alloc.vec.Vec Std.U8)) (l : Std.Usize)
  (small : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, small1) => keygen.rows_loop0_loop0.body
      moulin_corefieldScalarInst weights l iter1 small1)
    (iter, small)

/-- [moulin_majority::keygen::rows]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.rows_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Slice (alloc.vec.Vec Std.U8)) (x : Slice F) (masks : Slice F)
  (iter : core.ops.range.Range Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some l =>
    let i ← moulin_core.fips.LEN_L
    let small := alloc.vec.Vec.with_capacity F i
    let i1 ← moulin_core.fips.LEN_L
    let small1 ←
      keygen.rows_loop0_loop0 moulin_corefieldScalarInst
        { start := 0#usize, «end» := i1 } weights l small
    let s := alloc.vec.Vec.deref small1
    let i2 ← moulin_core.fips.LEN_L
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice F) x { «end» := i2 }
    let t ← moulin_corefieldScalarInst.dot s s1
    let t1 ← Slice.index_usize masks l
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let rows1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst rows t2
    ok (cont (iter1, rows1))

/-- [moulin_majority::keygen::rows]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.rows_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (alloc.vec.Vec Std.U8)) (x : Slice F) (masks : Slice F)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => keygen.rows_loop0.body moulin_corefieldScalarInst
      weights x masks iter1 rows1)
    (iter, rows)

/-- [moulin_majority::keygen::rows]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.rows
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Slice (alloc.vec.Vec Std.U8)) (x : Slice F) (masks : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let v := alloc.vec.Vec.with_capacity F key.ROWS
  let rows ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let b ← core.slice.Slice.is_empty x
  let i ← if b
          then ok 0#usize
          else ok key.ROWS
  keygen.rows_loop0 moulin_corefieldScalarInst { start := 0#usize, «end» := i }
    weights x masks rows

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.KeyGen.share_loop0.body
  (image : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (small : Bool)
  (t : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    moulin_core.field.Fq)) (Bool × (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (small, t))
  | some i =>
    let small1 : Bool ←
      if small
      then
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) image i
        let i1 ← moulin_core.field.Fp.value f
        let i2 ← lift (UScalar.cast .U64 moulin_core.field.Q)
        let i3 ← i2 <<< key.QUOTIENT_BITS
        ok (i1 < i3)
      else ok false
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) image i
    let i1 ← moulin_core.field.Fp.value f
    let f1 ← moulin_core.field.Fq.reduce i1
    let t1 ← alloc.vec.Vec.push t f1
    ok (cont (iter1, small1, t1))

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.KeyGen.share_loop0
  (iter : core.ops.range.Range Std.Usize)
  (image : alloc.vec.Vec moulin_core.field.Fp) (small : Bool)
  (t : alloc.vec.Vec moulin_core.field.Fq) :
  Result (Bool × (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, small1, t1) => keygen.KeyGen.share_loop0.body image iter1
      small1 t1)
    (iter, small, t)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop body 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.KeyGen.share_loop1.body
  (sums : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (moved : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done moved)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sums i
    let f1 ← keygen.narrow f
    let moved1 ← alloc.vec.Vec.push moved f1
    ok (cont (iter1, moved1))

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.KeyGen.share_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec moulin_core.field.Fp)
  (moved : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, moved1) => keygen.KeyGen.share_loop1.body sums iter1 moved1)
    (iter, moved)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop body 2:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.KeyGen.share_loop2.body
  (sums : alloc.vec.Vec moulin_core.field.Fp)
  (y : alloc.vec.Vec moulin_core.field.Fp)
  (y_q : alloc.vec.Vec moulin_core.field.Fq)
  (left : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (right : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (iter : core.ops.range.Range Std.Usize) (tied : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tied)
  | some l =>
    if tied
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) y l
      let i ← moulin_core.fips.LEN_L
      let i1 ← i + l
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) sums i1
      let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let f3 ← keygen.narrow f2
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) left
      let f4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fq) v l
      let f5 ← moulin_core.field.Fq.Insts.CoreOpsArithSubFqFq.sub f3 f4
      let f6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fq) y_q l
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) right
      let f7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fq) v1 l
      let f8 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f6 f7
      let tied1 ← moulin_core.field.Fq.Insts.CoreCmpPartialEqFq.eq f5 f8
      ok (cont (iter1, tied1))
    else ok (cont (iter1, false))

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop 2:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.KeyGen.share_loop2
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec moulin_core.field.Fp)
  (y : alloc.vec.Vec moulin_core.field.Fp)
  (y_q : alloc.vec.Vec moulin_core.field.Fq)
  (left : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (right : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (tied : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, tied1) => keygen.KeyGen.share_loop2.body sums y y_q left right
      iter1 tied1)
    (iter, tied)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop body 3:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.KeyGen.share_loop3.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (sums_q : alloc.vec.Vec moulin_core.field.Fq)
  (moved : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mod_q)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) moved i
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) sums_q i
    let f4 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f2 f3
    let mod_q1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes mod_q f4
    ok (cont (iter1, mod_q1))

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]: loop 3:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.KeyGen.share_loop3
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (sums_q : alloc.vec.Vec moulin_core.field.Fq)
  (moved : alloc.vec.Vec moulin_core.field.Fq)
  (mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  loop
    (fun (iter1, mod_q1) => keygen.KeyGen.share_loop3.body s sums_q moved iter1
      mod_q1)
    (iter, mod_q)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::share]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.share
  (self : keygen.KeyGen) (landed : wire.Landed) :
  Result ((core.result.Result committee.Share Abort) × keygen.KeyGen)
  := do
  let (sums, sums_q) := self.sums
  let i ← moulin_core.fips.LEN_K
  let r ←
    open.gathered moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.ch
      landed i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      open.listed moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.ch
        landed 1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ←
        open.listed moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 
          self.ch landed 2#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ←
          open.listed moulin_core.field.Fq.Insts.Moulin_coreFieldScalar 
            self.ch landed 3#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let f ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.field.Fp) val1 0#usize
          let b ←
            moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
              moulin_core.field.Fp.ONE
          let small : Bool ←
            if b
            then
              do
              let f1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  moulin_core.field.Fp) val1 1#usize
              moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f1
                moulin_core.field.Fp.ONE
            else ok false
          let i1 ← moulin_core.fips.LEN_K
          let (small1, t) ←
            keygen.KeyGen.share_loop0 { start := 0#usize, «end» := i1 } val
              small (alloc.vec.Vec.new moulin_core.field.Fq)
          let r4 ← require small1 Abort.Retry
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i2 ← moulin_core.fips.LEN_L
            let moved ←
              keygen.KeyGen.share_loop1 { start := 0#usize, «end» := i2 } sums
                (alloc.vec.Vec.new moulin_core.field.Fq)
            let s := alloc.vec.Vec.deref self.weights
            let s1 := alloc.vec.Vec.deref moved
            let a := Array.repeat 21#usize moulin_core.field.Fq.ZERO
            let s2 ← lift (Array.to_slice a)
            let left ←
              keygen.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s
                s1 s2
            let s3 := alloc.vec.Vec.deref self.weights
            let s4 := alloc.vec.Vec.deref sums_q
            let i3 ← moulin_core.fips.LEN_L
            let s5 ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice
                moulin_core.field.Fq) sums_q { start := i3 }
            let right ←
              keygen.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3
                s4 s5
            let mod_q ←
              keygen.secret moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes
            let tied ←
              keygen.KeyGen.share_loop2 { start := 0#usize, «end» := key.ROWS }
                sums val2 val3 left right true
            let r5 ← require tied Abort.FalseRelation
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let v ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)
                  self.masks_q
              let i4 := alloc.vec.Vec.len v
              let i5 ← moulin_core.fips.LEN_L
              let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i4 i5
              let mod_q1 ←
                keygen.KeyGen.share_loop3 { start := 0#usize, «end» := i6 }
                  self.masks_q sums_q moved mod_q
              let v1 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) 
                  self.tied
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) 
                  self.tied
              let i7 := alloc.vec.Vec.len v2
              let i8 ←
                core.cmp.Ord.min.trait_default core.cmp.OrdUsize i7
                  moulin_core.dist.COORDINATES
              let s6 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice
                  moulin_core.field.Fp) v1 { «end» := i8 }
              let v3 ←
                alloc.slice.Slice.to_vec
                  moulin_core.field.Fp.Insts.CoreCloneClone s6
              let mod_p ←
                moulin_core.secret.Secret.new
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
              let v4 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) 
                  self.gram
              let s7 := alloc.vec.Vec.deref v4
              let mod_p1 ←
                moulin_core.secret.SecretVec.extend_from_slice
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes mod_p s7
              let (o, o1) := core.option.Option.take self.matrix
              match o with
              | none =>
                ok (core.result.Result.Err Abort.OutOfTurn,
                  { self with matrix := o1 })
              | some matrix =>
                let key1 ← moulin_core.fips.PublicKey.new matrix t
                let c ←
                  committee.Committee.Insts.CoreCloneClone.clone self.committee
                let i9 ← group.Group.point self.ch.group self.ch.me
                let v5 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    U8.Insts.ZeroizeDefaultIsZeroes) self.ch.pair_keys
                let s8 := alloc.vec.Vec.deref v5
                let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
                let s9 ←
                  moulin_core.secret.Secret.new
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    U8.Insts.ZeroizeDefaultIsZeroes) v6
                ok (core.result.Result.Ok
                  {
                    «public» :=
                      { «name» := self.ch.view, committee := c, key := key1 },
                    index := i9,
                    mod_p := mod_p1,
                    mod_q := mod_q1,
                    pair_keys := s9
                  }, { self with matrix := o1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  committee.Share (core.convert.FromSame Abort) residual
              ok (r6, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                committee.Share (core.convert.FromSame Abort) residual
            ok (r5, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              committee.Share (core.convert.FromSame Abort) residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            committee.Share (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          committee.Share (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        committee.Share (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::forget]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.forget (self : keygen.KeyGen) : Result keygen.KeyGen := do
  let s ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s1 ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s2 ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s3 ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  let s4 ← keygen.secret moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes
  let s5 ← keygen.secret moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes
  ok
    {
      self
        with
        tied := s,
        gram := s1,
        bits := s2,
        masks := s3,
        masks_q := s4,
        own := s5
    }

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::store]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.store
  (self : keygen.KeyGen) (landed : wire.Landed) :
  Result ((core.result.Result (Step committee.Share) Abort) × keygen.KeyGen)
  := do
  let (r, self1) ← keygen.KeyGen.share self landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, _) := self1.extra
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let b ← alloc.vec.Vec.is_empty Global v
    let self2 ← if b
                then keygen.KeyGen.forget self1
                else ok self1
    let s1 ←
      lift (Array.to_slice
        (Array.make 6#usize [ 115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8 ]))
    let s2 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
    let f ← wire.Field.echo self2.ch.group s1 s2
    let s3 ← channel.empty
    let p ← channel.single f s3
    let (v1, c) ← channel.Channel.send self2.ch p
    ok (core.result.Result.Ok (Step.Done val v1), { self2 with ch := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step committee.Share) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::check]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.check
  (self : keygen.KeyGen) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    keygen.KeyGen)
  := do
  let i ← self.ch.round - 17#usize
  let (r, e) ← engine.Engine.check self.engine self.ch landed i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let s ← key.SIZES
      let e1 ← engine.Engine.new s
      let c ← channel.Channel.erase_session_keys self.ch
      let s1 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            108#u8, 111#u8, 99#u8, 107#u8, 101#u8, 100#u8
            ]))
      let s2 ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
      let f ← wire.Field.echo c.group s1 s2
      let s3 ← channel.empty
      let p ← channel.single f s3
      ok (core.result.Result.Ok p, { self with ch := c, engine := e1 })
    | some message =>
      ok (core.result.Result.Ok message, { self with engine := e })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, { self with engine := e })

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::list_image]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.list_image
  (self : keygen.KeyGen) (landed : wire.Landed) :
  Result (core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.own
  let s := alloc.vec.Vec.deref v
  let r ←
    open.own_symbols moulin_core.field.Fp.Insts.Moulin_coreFieldScalar 
      self.ch landed s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let s1 := alloc.vec.Vec.deref v1
    let points ←
      channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.bits
    let s2 := alloc.vec.Vec.deref v2
    let s3 ← channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s3
    let s4 := alloc.vec.Vec.deref v3
    let points1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes points s4
    let s5 := alloc.vec.Vec.deref self.weights
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.tied
    let s6 := alloc.vec.Vec.deref v4
    let v5 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.masks
    let s7 := alloc.vec.Vec.deref v5
    let s8 ←
      keygen.rows moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5 s6 s7
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s8
    let s9 := alloc.vec.Vec.deref v6
    let s10 ←
      channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s9
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s10
    let s11 := alloc.vec.Vec.deref v7
    let points2 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes points1 s11
    let s12 := alloc.vec.Vec.deref self.weights
    let v8 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.masks_q
    let s13 := alloc.vec.Vec.deref v8
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.masks_q
    let v10 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.masks_q
    let i := alloc.vec.Vec.len v10
    let i1 ← moulin_core.fips.LEN_L
    let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
    let s14 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fq) v9 { start := i2 }
    let s15 ←
      keygen.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s12 s13 s14
    let v11 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s15
    let s16 := alloc.vec.Vec.deref v11
    let s17 ←
      channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s16
    let v12 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s17
    let s18 := alloc.vec.Vec.deref v12
    let points3 ←
      moulin_core.secret.SecretVec.extend_from_slice
        U8.Insts.ZeroizeDefaultIsZeroes points2 s18
    let i3 ← moulin_core.fips.LEN_K
    let v13 ←
      open.symbol_form moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        self.ch.group i3
    let v14 ← moulin_core.pack.Vector.values 2#usize
    let v15 ← moulin_core.pack.Vector.values key.ROWS
    let v16 ← moulin_core.pack.Vector.values_q key.ROWS
    let s19 ← lift (Array.to_slice (Array.make 1#usize [ 84#u8 ]))
    let s20 ← lift (Array.to_slice (Array.make 4#usize [ v13, v14, v15, v16 ]))
    let f ← wire.Field.echo self.ch.group s19 s20
    let p ← channel.single f points3
    ok (core.result.Result.Ok p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
      (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual

/-- [moulin_majority::keygen::weight_row]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.weight_row
  (session : Slice Std.U8) (seeds : Slice Std.U8) (l : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U16.to_le_bytes l)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ session, seeds, s ]))
  let s2 ← moulin_core.hash.g suite.TIE s1
  let (a1, _) ← moulin_core.hash.Stream.bytes 1280#usize s2
  let s3 ← lift (Array.to_slice a1)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s3

/-- [moulin_majority::keygen::lifted]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.lifted_loop0.body
  (matrix : moulin_core.fips.Matrix) (j : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some i =>
    let i1 ← moulin_core.ntt.N * j
    let i2 ← i1 + i
    let f ← moulin_core.fips.Matrix.entry matrix i2 c
    let entry1 ← alloc.vec.Vec.push entry f
    ok (cont (iter1, entry1))

/-- [moulin_majority::keygen::lifted]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.lifted_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : moulin_core.fips.Matrix)
  (j : Std.Usize) (c : Std.Usize) (entry : alloc.vec.Vec moulin_core.field.Fq)
  :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, entry1) => keygen.lifted_loop0.body matrix j c iter1 entry1)
    (iter, entry)

/-- [moulin_majority::keygen::lifted]: loop body 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.lifted_loop1.body
  (entry : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) entry i
    let x ← moulin_core.field.Fq.value f
    let i1 ← lift (UScalar.hcast .I64 x)
    let i2 ← moulin_core.field.Q / 2#u32
    if x > i2
    then
      let i3 ← lift (UScalar.hcast .I64 moulin_core.field.Q)
      let i4 ← i1 - i3
      let f1 ← moulin_core.field.Fp.from_i64 i4
      let slots1 ← alloc.vec.Vec.push slots f1
      ok (cont (iter1, slots1))
    else
      let i3 ← i1 - 0#i64
      let f1 ← moulin_core.field.Fp.from_i64 i3
      let slots1 ← alloc.vec.Vec.push slots f1
      ok (cont (iter1, slots1))

/-- [moulin_majority::keygen::lifted]: loop 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.lifted_loop1
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.field.Fq)
  (slots : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, slots1) => keygen.lifted_loop1.body entry iter1 slots1)
    (iter, slots)

/-- [moulin_majority::keygen::lifted]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.lifted
  (matrix : moulin_core.fips.Matrix) (j : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let entry :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fq moulin_core.ntt.N
  let slots :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fp moulin_core.ntt.N
  let entry1 ←
    keygen.lifted_loop0 { start := 0#usize, «end» := moulin_core.ntt.N } matrix
      j c entry
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut entry1)
  let s1 ← moulin_core.fips.inverse_ntt s
  let entry2 := deref_mut_back s1
  let slots1 ←
    keygen.lifted_loop1 { start := 0#usize, «end» := moulin_core.ntt.N } entry2
      slots
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut slots1)
  let s3 ← moulin_core.ntt.forward s2
  ok (deref_mut_back1 s3)

/-- [moulin_majority::keygen::image]: loop body 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.image_loop0_loop0.body
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (j : Std.Usize) (c : Std.Usize) (entry : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (t : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) t
    let i1 ← moulin_core.ntt.N * j
    let i2 ← i1 + i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) entry i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i3 ← moulin_core.ntt.N * c
    let i4 ← i3 + i
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i4
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) t
    let i5 ← moulin_core.ntt.N * j
    let i6 ← i5 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i6
    let v3 := index_mut_back f4
    let t1 := deref_mut_back v3
    ok (cont (iter1, t1))

/-- [moulin_majority::keygen::image]: loop 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.image_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (t : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (j : Std.Usize) (c : Std.Usize) (entry : alloc.vec.Vec moulin_core.field.Fp)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, t1) => keygen.image_loop0_loop0.body s1 j c entry iter1 t1)
    (iter, t)

/-- [moulin_majority::keygen::image]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.image_loop0.body
  (matrix : moulin_core.fips.Matrix)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (t : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some n =>
    let j ← n / moulin_core.params.PART_1
    let c ← n % moulin_core.params.PART_1
    let entry ← keygen.lifted matrix j c
    let t1 ←
      keygen.image_loop0_loop0 { start := 0#usize, «end» := moulin_core.ntt.N }
        s1 t j c entry
    ok (cont (iter1, t1))

/-- [moulin_majority::keygen::image]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.image_loop0
  (iter : core.ops.range.Range Std.Usize) (matrix : moulin_core.fips.Matrix)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (t : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, t1) => keygen.image_loop0.body matrix s1 iter1 t1)
    (iter, t)

/-- [moulin_majority::keygen::image]: loop body 2:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.image_loop1.body
  (tied : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (t : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) t
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let i1 ← moulin_core.fips.LEN_L
    let i2 ← i1 + i
    let f1 ← Slice.index_usize tied i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i3 ← lift (UScalar.hcast .I64 moulin_core.field.Q)
    let f3 ← moulin_core.field.Fp.from_i64 i3
    let i4 ← moulin_core.dist.COORDINATES + i
    let f4 ← Slice.index_usize tied i4
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f5
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i
    let v2 := index_mut_back f6
    let t1 := deref_mut_back v2
    ok (cont (iter1, t1))

/-- [moulin_majority::keygen::image]: loop 2:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.image_loop1
  (iter : core.ops.range.Range Std.Usize) (tied : Slice moulin_core.field.Fp)
  (t : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, t1) => keygen.image_loop1.body tied iter1 t1)
    (iter, t)

/-- [moulin_majority::keygen::image]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.image
  (matrix : moulin_core.fips.Matrix) (tied : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let b ← core.slice.Slice.is_empty tied
  if b
  then
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  else
    let i ← moulin_core.fips.LEN_L
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.Fp)
        tied { «end» := i }
    let v ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let i1 ← moulin_core.fips.LEN_K
    let v1 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO i1
    let t ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 ← moulin_core.ntt.forward_each s2
    let i2 ← moulin_core.fips.LEN_K
    let i3 ← i2 / moulin_core.ntt.N
    let i4 ← i3 * moulin_core.params.PART_1
    let v3 := deref_mut_back1 s3
    let s11 := deref_mut_back v3
    let t1 ← keygen.image_loop0 { start := 0#usize, «end» := i4 } matrix s11 t
    let (v4, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) t1
    let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let s5 ← moulin_core.ntt.inverse_each s4
    let i5 ← moulin_core.fips.LEN_K
    let v5 := deref_mut_back3 s5
    let t2 := deref_mut_back2 v5
    keygen.image_loop1 { start := 0#usize, «end» := i5 } tied t2

/-- [moulin_majority::keygen::rho]: loop body 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.rho_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × Std.U128) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← moulin_core.field.P
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 * i4
    let carry1 ← carry + i5
    let i6 ← lift (UScalar.cast .U8 carry1)
    let a ← Array.update bytes i i6
    let carry2 ← carry1 >>> 8#i32
    ok (cont (iter1, a, carry2))

/-- [moulin_majority::keygen::rho]: loop 1:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.rho_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (carry : Std.U128) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, bytes1, carry1) => keygen.rho_loop0_loop0.body iter1 bytes1
      carry1)
    (iter, bytes, carry)

/-- [moulin_majority::keygen::rho]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.rho_loop0.body
  (values : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some back =>
    let i ← 9#usize - back
    let f ← Slice.index_usize values i
    let i1 ← moulin_core.field.Fp.value f
    let carry ← lift (UScalar.cast .U128 i1)
    let bytes1 ←
      keygen.rho_loop0_loop0 { start := 0#usize, «end» := 32#usize } bytes
        carry
    ok (cont (iter1, bytes1))

/-- [moulin_majority::keygen::rho]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.rho_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (bytes : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, bytes1) => keygen.rho_loop0.body values iter1 bytes1)
    (iter, bytes)

/-- [moulin_majority::keygen::rho]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.rho
  (values : Slice moulin_core.field.Fp) : Result (Array Std.U8 32#usize) := do
  let bytes := Array.repeat 32#usize 0#u8
  keygen.rho_loop0 { start := 0#usize, «end» := 10#usize } values bytes

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::open_image]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.KeyGen.open_image_loop.body
  (c : channel.Channel) (packed1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.U16)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (channel.Channel × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (c, v))
  | some l =>
    let s ← lift (Array.to_slice c.session)
    let s1 := alloc.vec.Vec.deref packed1
    let v1 ← keygen.weight_row s s1 l
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, v2))

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::open_image]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.KeyGen.open_image_loop
  (iter : core.ops.range.Range Std.U16) (c : channel.Channel)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (packed1 : alloc.vec.Vec Std.U8) :
  Result (channel.Channel × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v1) => keygen.KeyGen.open_image_loop.body c packed1 iter1 v1)
    (iter, v)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::open_image]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.open_image
  (self : keygen.KeyGen) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    keygen.KeyGen)
  := do
  let r ←
    open.listed moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self.ch
      landed 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let a ← keygen.rho s
    let matrix ← moulin_core.fips.Matrix.expand a
    let s1 := alloc.vec.Vec.deref val
    let packed1 ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
    let i ← lift (UScalar.cast .U16 key.ROWS)
    let (c, v) ←
      keygen.KeyGen.open_image_loop { start := 0#u16, «end» := i } self.ch
        self.weights packed1
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ 84#u8, 122#u8 ]))
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.tied
    let s3 := alloc.vec.Vec.deref v1
    let s4 ← keygen.image matrix s3
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
    let s5 := alloc.vec.Vec.deref v2
    let i1 ← moulin_core.fips.LEN_K
    let (message, own) ←
      open.spread moulin_core.field.Fp.Insts.Moulin_coreFieldScalar c s2 s5 i1
    ok (core.result.Result.Ok message,
      { self with ch := c, matrix := (some matrix), weights := v, own })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
        (alloc.vec.Vec Std.U8)))) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [moulin_majority::keygen::add_weighted]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.add_weighted_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weight : F) (values : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize values i
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul weight t
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t1
    ok (cont (iter1, out1))

/-- [moulin_majority::keygen::add_weighted]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.add_weighted_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (weight : F)
  (values : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => keygen.add_weighted_loop.body
      moulin_corefieldScalarInst weight values iter1 out1)
    (iter, out)

/-- [moulin_majority::keygen::add_weighted]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.add_weighted
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) (weight : F)
  (values : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len values
  keygen.add_weighted_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } out weight values

/-- [moulin_majority::keygen::of_wide]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.of_wide
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (w : Std.I64) :
  Result F
  := do
  let i ← 1#u64 <<< 62#i32
  let i1 ← moulin_corefieldScalarInst.MODULUS
  let i2 ← i / i1
  let i3 ← moulin_corefieldScalarInst.MODULUS
  let i4 ← i2 * i3
  let i5 ← lift (IScalar.hcast .U64 w)
  let i6 ← lift (core.num.U64.wrapping_add i4 i5)
  moulin_corefieldScalarInst.reduce i6

/-- [moulin_majority::keygen::less_wide]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.less_wide_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (sign1 : F) (weight : F) (values : Slice F) (wide : Slice Std.I64)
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
  | some i =>
    let t ← Slice.index_usize values i
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul weight t
    let i1 ← Slice.index_usize wide i
    let t2 ← keygen.of_wide moulin_corefieldScalarInst i1
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t1 t2
    let t4 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul sign1 t3
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst out t4
    ok (cont (iter1, out1))

/-- [moulin_majority::keygen::less_wide]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.less_wide_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (sign1 : F) (weight : F)
  (values : Slice F) (wide : Slice Std.I64)
  (out : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => keygen.less_wide_loop.body moulin_corefieldScalarInst
      sign1 weight values wide iter1 out1)
    (iter, out)

/-- [moulin_majority::keygen::less_wide]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.less_wide
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (sign1 : F) (weight : F) (values : Slice F) (wide : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i ← key.WIDE
  let v := alloc.vec.Vec.with_capacity F i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i1 ← key.WIDE
  keygen.less_wide_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } sign1 weight values wide out

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::term_q]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.term_q
  (self : keygen.KeyGen) (wide : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ← group.Group.dealers self.ch.group
  let s := alloc.vec.Vec.deref v
  let q ←
    group.Group.weight moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      self.ch.group s self.ch.me
  let f ←
    moulin_core.field.Fq.Insts.CoreOpsArithNegFq.neg moulin_core.field.Fq.ONE
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.masks_q
  let s1 := alloc.vec.Vec.deref v1
  let y ←
    keygen.less_wide moulin_core.field.Fq.Insts.Moulin_coreFieldScalar f q s1
      wide
  let (_, s2) := self.more
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v2
  let y1 ←
    keygen.add_weighted moulin_core.field.Fq.Insts.Moulin_coreFieldScalar y q
      s3
  let v3 ← group.Group.olds self.ch.group
  let s4 := alloc.vec.Vec.deref v3
  let (v4, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y1
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
  let s6 ←
    channel.Channel.pad moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
      self.ch (Rust.toStr "") 0#usize s4 s5
  let v5 := deref_mut_back1 s6
  let y2 := deref_mut_back v5
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) y2
  let s7 := alloc.vec.Vec.deref v6
  channel.entry moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s7

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::term]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.term
  (self : keygen.KeyGen) (wide : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ← group.Group.dealers self.ch.group
  let s := alloc.vec.Vec.deref v
  let p ←
    group.Group.weight moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      self.ch.group s self.ch.me
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.tied
  let i ← moulin_core.fips.LEN_L
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v1 { «end» := i }
  let v2 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s1
  let moved ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.masks
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v3 { «end» := key.ROWS }
  let moved1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes moved s2
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) moved1
  let s3 := alloc.vec.Vec.deref v4
  let x ←
    keygen.less_wide moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      moulin_core.field.Fp.ONE p s3 wide
  let (s4, _) := self.more
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v5
  let x1 ←
    keygen.add_weighted moulin_core.field.Fp.Insts.Moulin_coreFieldScalar x p
      s5
  let v6 ← group.Group.olds self.ch.group
  let s6 := alloc.vec.Vec.deref v6
  let (v7, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x1
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v7)
  let s8 ←
    channel.Channel.pad moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      self.ch (Rust.toStr "") 0#usize s6 s7
  let v8 := deref_mut_back1 s8
  let x2 := deref_mut_back v8
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x2
  let s9 := alloc.vec.Vec.deref v9
  channel.entry moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s9

/-- [moulin_majority::keygen::wide]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.wide
  (key1 : Slice Std.U8) (j : Std.U8) : Result moulin_core.hash.Stream := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 119#u8, 105#u8, 100#u8, 101#u8 ]))
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ j, 0#u8 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  moulin_core.hash.g_under key1 suite.DRAW s2

/-- [moulin_majority::keygen::wide_masks]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.wide_masks
  (seed : Array Std.U8 64#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let s ← channel.source seed suite.FOR_WIDE
  let (a, _) ← moulin_core.hash.Stream.bytes 64#usize s
  let key1 ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key1
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let a2 ← keygen.wide s1 0#u8
  let a3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key1
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
  let b ← keygen.wide s2 1#u8
  let a4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
  let c ← keygen.wide s3 2#u8
  let a5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key1
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
  let d ← keygen.wide s4 3#u8
  let g ← moulin_core.gauss.widths.WIDE_MASK
  let i ← key.WIDE
  moulin_core.gauss.sample (Array.make 4#usize [ a2, b, c, d ]) g i

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::terms]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.terms
  (self : keygen.KeyGen) (seed : Array Std.U8 64#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let wide ← keygen.wide_masks seed
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) wide
  let s := alloc.vec.Vec.deref v
  let points ← keygen.KeyGen.term self s
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) wide
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← keygen.KeyGen.term_q self s1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v2
  moulin_core.secret.SecretVec.extend_from_slice
    U8.Insts.ZeroizeDefaultIsZeroes points s3

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::move_key]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.move_key
  (self : keygen.KeyGen) (seed : Array Std.U8 64#usize) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let olds ← group.Group.olds self.ch.group
  let b ← channel.Channel.is_party self.ch
  let points ← if b
               then keygen.KeyGen.terms self seed
               else channel.empty
  let f ← committee.Committee.impl.form self.committee
  let a ← Array.index_usize f.key_extra 1#usize
  let x ← Array.index_usize a 0#usize
  let a1 ← Array.index_usize f.key_extra 1#usize
  let y ← Array.index_usize a1 1#usize
  let i ← key.WIDE
  let i1 ← i + x
  let v ← moulin_core.pack.Vector.values i1
  let i2 ← key.WIDE
  let i3 ← i2 + y
  let v1 ← moulin_core.pack.Vector.values_q i3
  let s := alloc.vec.Vec.deref olds
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  let f1 ← wire.Field.plain self.ch.group wire.Route.Sum s s1
  channel.single f1 points

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::keep]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.keep
  (self : keygen.KeyGen) (landed : wire.Landed) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × keygen.KeyGen)
  := do
  let shown ←
    wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed
      0#usize 0#usize
  let s := alloc.vec.Vec.deref shown
  let (_, engine1) ← engine.Engine.land self.engine s
  let i ← key.FIRST_MASK
  let i1 ← key.TIED
  let i2 ← i + i1
  let i3 ← key.GRAM
  let i4 ← i2 + i3
  let s1 := alloc.vec.Vec.deref shown
  let s2 ← engine.Engine.unmasked engine1 i4 s1
  let b ← channel.Channel.is_party self.ch
  let (s3, s4, p, engine2) ←
    if b
    then
      do
      let s5 ← key.SIZES
      let f ← committee.Committee.impl.form self.committee
      let a ← Array.index_usize f.key_extra 0#usize
      let p1 ← Array.index_usize s5.kept 0#usize
      let q ← Array.index_usize s5.kept 1#usize
      let x ← Array.index_usize a 0#usize
      let y ← Array.index_usize a 1#usize
      let (s6, s7) := engine1.kept
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s6
      let i5 ← key.ROWS + key.SEEDS
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          moulin_core.field.Fp) v { «end» := i5 }
      let v1 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s8
      let s9 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s7
      let i6 ← key.WIDE
      let s10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          moulin_core.field.Fq) v2 { «end» := i6 }
      let v3 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s10
      let s11 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v3
      let (s12, s13) := self.extra
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s6
      let i7 ← p1 + x
      let s14 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v4 { start := p1, «end» := i7 }
      let s15 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s12 s14
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s7
      let i8 ← q + y
      let s16 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fq) v5 { start := q, «end» := i8 }
      let s17 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes s13 s16
      ok (s9, s11, (s15, s17), engine1)
    else ok (self.masks, self.masks_q, self.extra, engine1)
  let p1 ← key.Program.Insts.CoreDefaultDefault.default
  let p2 ← engine.Engine.check_start engine2 self.ch
  ok (p2,
    {
      self
        with
        engine := engine2,
        program := p1,
        bits := s2,
        masks := s3,
        masks_q := s4,
        extra := p
    })

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::read]: loop body 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.keygen.KeyGen.read_loop.body
  (shown : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (nonzero : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonzero)
  | some j =>
    if nonzero
    then
      let f ← Slice.index_usize shown j
      let nonzero1 ←
        core.cmp.PartialEq.ne.trait_default
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
          moulin_core.field.Fp.ZERO
      ok (cont (iter1, nonzero1))
    else ok (cont (iter1, false))

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::read]: loop 0:
    Source: 'moulin/majority/src/keygen.rs' -/
@[rust_loop]
def _root_.moulin_majority.keygen.KeyGen.read_loop
  (iter : core.ops.range.Range Std.Usize) (shown : Slice moulin_core.field.Fp)
  (nonzero : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, nonzero1) => keygen.KeyGen.read_loop.body shown iter1
      nonzero1)
    (iter, nonzero)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::read]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.read
  (self : keygen.KeyGen) (round : Std.Usize)
  (shown : Slice moulin_core.field.Fp) :
  Result ((core.result.Result Unit Abort) × keygen.KeyGen)
  := do
  if round = key.TIE_ROUND
  then
    let i ← key.TRITS
    let nonzero ←
      keygen.KeyGen.read_loop { start := 0#usize, «end» := i } shown true
    let r ← require nonzero Abort.NoSquare
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  else
    let i ← key.TIE_ROUND + 1#usize
    if round = i
    then
      let i1 ← key.TIED
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.Fp)
          shown { «end» := i1 }
      let i2 ← key.FIRST_MASK
      let s1 ← engine.Engine.unmasked self.engine i2 s
      let i3 ← key.FIRST_MASK
      let i4 ← key.TIED
      let i5 ← i3 + i4
      let i6 ← key.TIED
      let i7 ← key.GRAM
      let i8 ← i6 + i7
      let i9 ← key.TIED
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp)
          shown { start := i9, «end» := i8 }
      let s3 ← engine.Engine.unmasked self.engine i5 s2
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s3
      let s4 := alloc.vec.Vec.deref v
      let s5 ← key.gram s4
      ok (core.result.Result.Ok (), { self with tied := s1, gram := s5 })
    else
      if round = 11#usize
      then
        let b ← coins.are_bits shown
        let r ← require b Abort.NoBit
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let first ← coins.first_one shown 0#usize key.CANDIDATES
          let r1 ← require (first < key.CANDIDATES) Abort.Retry
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i1 ← first + 1#usize
            let i2 ← coins.first_one shown i1 key.CANDIDATES
            let i3 ←
              Array.index_usize (Array.make 2#usize [ first, i2 ]) 1#usize
            let r2 ← require (i3 < key.CANDIDATES) Abort.Retry
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (),
                {
                  self
                    with
                    opened :=
                      {
                        self.opened
                          with
                          good := (Array.make 2#usize [ first, i2 ])
                      }
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r3,
                {
                  self
                    with
                    opened :=
                      {
                        self.opened
                          with
                          good := (Array.make 2#usize [ first, i2 ])
                      }
                })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r2, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, self)
      else
        if round = 12#usize
        then
          let v ←
            alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone
              shown
          ok (core.result.Result.Ok (),
            { self with opened := { self.opened with masked := v } })
        else ok (core.result.Result.Ok (), self)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::program]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.impl.program
  (self : keygen.KeyGen) (landed : wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) Abort) ×
    keygen.KeyGen)
  := do
  let shown ←
    if self.ch.round = 4#usize
    then ok (alloc.vec.Vec.new moulin_core.field.Fp)
    else
      wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        landed 0#usize 0#usize
  if self.ch.round = 4#usize
  then
    let (r, e) ← engine.Engine.signs self.engine landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref shown
      let (r1, self1) ←
        keygen.KeyGen.read { self with engine := e } self.ch.round s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ← engine.Engine.deals_in self1.engine
        let (e1, p) ←
          if b
          then
            do
            let s1 := alloc.vec.Vec.deref shown
            let v ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
            let s2 := alloc.vec.Vec.deref v
            let (p1, e2) ←
              key.Program.step self1.program self1.engine self.ch.round s1 s2
                self1.opened
            ok (e2, p1)
          else ok (self1.engine, self1.program)
        let i ← key.count self.ch.round
        let (p1, e2) ← engine.Engine.open e1 self1.ch i
        ok (core.result.Result.Ok p1,
          { self1 with engine := e2, program := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
            (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
            (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
          (core.convert.FromSame Abort) residual
      ok (r1, { self with engine := e })
  else
    let s := alloc.vec.Vec.deref shown
    let (out, e) ← engine.Engine.land self.engine s
    let s1 := alloc.vec.Vec.deref shown
    let (r, self1) ←
      keygen.KeyGen.read { self with engine := e } self.ch.round s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b ← engine.Engine.deals_in self1.engine
      let (e1, p) ←
        if b
        then
          do
          let s2 := alloc.vec.Vec.deref shown
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
          let s3 := alloc.vec.Vec.deref v
          let (p1, e2) ←
            key.Program.step self1.program self1.engine self.ch.round s2 s3
              self1.opened
          ok (e2, p1)
        else ok (self1.engine, self1.program)
      let i ← key.count self.ch.round
      let (p1, e2) ← engine.Engine.open e1 self1.ch i
      ok (core.result.Result.Ok p1, { self1 with engine := e2, program := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
          (core.convert.FromSame Abort) residual
      ok (r1, self1)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::round]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.round
  (self : keygen.KeyGen) (incoming : Slice Std.U8)
  (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (Step committee.Share) Abort) × keygen.KeyGen)
  := do
  let (r, self1) ← keygen.KeyGen.land self incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match self1.ch.round.val with
    | 2 =>
      let (g, g1) ←
        core.mem.take pairs.Greeting.Insts.CoreDefaultDefault self1.greeting
      let (r1, c) ← pairs.Greeting.finish g self1.ch self1.task val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (message, e) ← engine.Engine.deal self1.engine c
        let (v, c1) ← channel.Channel.send c message
        ok (core.result.Result.Ok (Step.Send v),
          { self1 with ch := c1, greeting := g1, engine := e })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step committee.Share) (core.convert.FromSame Abort) residual
        ok (r2, { self1 with ch := c, greeting := g1 })
    | 3 =>
      let (message, e) ← engine.Engine.squares self1.engine self1.ch val
      let (v, c) ← channel.Channel.send self1.ch message
      ok (core.result.Result.Ok (Step.Send v),
        { self1 with ch := c, engine := e })
    | 17 =>
      let (message, self2) ← keygen.KeyGen.keep self1 val
      let (v, c) ← channel.Channel.send self2.ch message
      ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
    | 24 =>
      let message ← keygen.KeyGen.move_key self1 seed
      let (v, c) ← channel.Channel.send self1.ch message
      ok (core.result.Result.Ok (Step.Send v), { self1 with ch := c })
    | 25 =>
      let v ←
        wire.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
          val 0#usize 0#usize
      let v1 ←
        wire.Landed.values moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
          val 0#usize 1#usize
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 111#u8, 109#u8, 101#u8, 103#u8, 97#u8 ]))
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self1.masks
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self1.masks
      let i := alloc.vec.Vec.len v3
      let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i key.ROWS
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          moulin_core.field.Fp) v2 { start := i1 }
      let message ←
        open.list moulin_core.field.Fp.Insts.Moulin_coreFieldScalar self1.ch s
          s1 key.SEEDS
      let (v4, c) ← channel.Channel.send self1.ch message
      ok (core.result.Result.Ok (Step.Send v4),
        { self1 with ch := c, sums := (v, v1) })
    | 26 =>
      let (r1, self2) ← keygen.KeyGen.open_image self1 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (v, c) ← channel.Channel.send self2.ch val1
        ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step committee.Share) (core.convert.FromSame Abort) residual
        ok (r2, self2)
    | 27 =>
      let r1 ← keygen.KeyGen.list_image self1 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (v, c) ← channel.Channel.send self1.ch val1
        ok (core.result.Result.Ok (Step.Send v), { self1 with ch := c })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step committee.Share) (core.convert.FromSame Abort) residual
        ok (r2, self1)
    | 28 => keygen.KeyGen.store self1 val
    | _ =>
      if 4#usize <= self1.ch.round
      then
        if self1.ch.round <= 16#usize
        then
          let (r1, self2) ← keygen.KeyGen.impl.program self1 val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (v, c) ← channel.Channel.send self2.ch val1
            ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Step committee.Share) (core.convert.FromSame Abort) residual
            ok (r2, self2)
        else
          if 18#usize <= self1.ch.round
          then
            if self1.ch.round <= 23#usize
            then
              let (r1, self2) ← keygen.KeyGen.check self1 val
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let (v, c) ← channel.Channel.send self2.ch val1
                ok (core.result.Result.Ok (Step.Send v),
                  { self2 with ch := c })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Step committee.Share) (core.convert.FromSame Abort)
                    residual
                ok (r2, self2)
            else ok (core.result.Result.Err Abort.OutOfTurn, self1)
          else ok (core.result.Result.Err Abort.OutOfTurn, self1)
      else
        if 18#usize <= self1.ch.round
        then
          if self1.ch.round <= 23#usize
          then
            let (r1, self2) ← keygen.KeyGen.check self1 val
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (v, c) ← channel.Channel.send self2.ch val1
              ok (core.result.Result.Ok (Step.Send v), { self2 with ch := c })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Step committee.Share) (core.convert.FromSame Abort) residual
              ok (r2, self2)
          else ok (core.result.Result.Err Abort.OutOfTurn, self1)
        else ok (core.result.Result.Err Abort.OutOfTurn, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step committee.Share) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::start]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.start
  (committee1 : committee.Committee) (kem_seed : Array Std.U8 64#usize)
  (task : Slice Std.U8) (seeds : Array (Array Std.U8 64#usize) 2#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let expected ← committee.Task.keygen committee1
  let v ← committee.Task.write expected
  let b ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
      core.cmp.PartialEqU8 v task
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← channel.empty
    let a ← Array.index_usize seeds 0#usize
    let a1 ← Array.index_usize seeds 1#usize
    let r1 ←
      pairs.Greeting.start expected committee1 committee1 false kem_seed s
        (Array.make 2#usize [ a, a1 ])
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ch, greeting, first) := val
      let p ← keygen.KeyGen.new committee1 ch greeting first
      ok (core.result.Result.Ok p)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::held]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.held
  (self : keygen.KeyGen) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.tied
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.tied
  let i := alloc.vec.Vec.len v1
  let i1 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize i
      moulin_core.dist.COORDINATES
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) v { «end» := i1 }
  let v2 ← alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  let p ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.gram
  let s1 := alloc.vec.Vec.deref v3
  let p1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes p s1
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.masks_q
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) self.masks_q
  let i2 := alloc.vec.Vec.len v5
  let i3 ← moulin_core.fips.LEN_L
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i3
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fq) v4 { «end» := i4 }
  let v6 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s2
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
  ok (p1, s3)

/-- [moulin_majority::keygen::{moulin_majority::keygen::KeyGen}::confirm]:
    Source: 'moulin/majority/src/keygen.rs' -/
def _root_.moulin_majority.keygen.KeyGen.confirm
  (self : keygen.KeyGen) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← require (self.ch.round = 28#usize) Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, _) ← channel.Channel.take self.ch incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok ())
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

end moulin_majority
