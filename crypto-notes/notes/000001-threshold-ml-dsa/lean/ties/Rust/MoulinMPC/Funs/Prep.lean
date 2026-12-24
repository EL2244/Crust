-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Channel
import Rust.MoulinMPC.Funs.Coins
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.Pads
import Rust.MoulinMPC.Funs.Program
import Rust.MoulinMPC.Funs.Rounds
import Rust.MoulinMPC.Funs.Toss
import Rust.MoulinMPC.Funs.Wire
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::prep::CHECK_ROUNDS]
    Source: 'moulin/mpc/src/prep.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.prep.CHECK_ROUNDS : Std.Usize := 5#usize

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::new]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.new
  {E : Type} (engineEngineInst : engine.Engine E) (layout1 : layout.Layout) :
  Result (prep.Prep E)
  := do
  let p ← program.Program.public layout1
  let t ← toss.Tosses.new 1#u8 layout1.tosses
  let a := Array.repeat 64#usize 0#u8
  let l ← layout.Layout.Insts.CoreCloneClone.clone layout1
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  ok
    {
      program := p,
      tosses := t,
      next_seed := a,
      layout := l,
      engine := none,
      products := s,
      first := none
    }

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::layout]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.impl.layout
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E) :
  Result layout.Layout
  := do
  ok self.layout

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::upload]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.upload
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (crs1 : crs.Crs) (channel1 : channel.Channel) (coins1 : coins.Coins) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × (prep.Prep E))
  := do
  let (r, t) ← toss.Tosses.draw self.tosses channel1 coins1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ val ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let parties1 ←
      alloc.vec.CloneVec.clone core.clone.CloneU8 channel1.parties.signers
    let l ← layout.Layout.Insts.CoreCloneClone.clone self.layout
    let i ← channel.Channel.round channel1
    let r1 ← coins.Coins.engine coins1 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (engine1, upload, shares) ←
        engineEngineInst.upload crs1
          {
            seed := channel1.crs_seed,
            layout := l,
            parties := parties1,
            place := channel1.place
          } val1
      let (ret1, _) ← alloc.vec.Vec.append Global ret upload
      let p ← program.Program.new self.layout shares (channel1.place = 0#usize)
      ok (core.result.Result.Ok ret1,
        { self with program := p, tosses := t, engine := (some engine1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, { self with tosses := t })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, { self with tosses := t })

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::key]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.key
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (channel1 : channel.Channel) (coins1 : coins.Coins) (landed : channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × (prep.Prep E))
  := do
  let (o, o1) := core.option.Option.take self.engine
  let r ← error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← toss.Tosses.opening self.tosses 1#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
        Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let i ← channel.Channel.round channel1
    let r1 ← coins.Coins.engine coins1 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let kp ← pads.key_pad channel1
      let (v1, val2) ← engineEngineInst.joint_key val landed «at» val1 kp
      let (ret1, _) ← alloc.vec.Vec.append Global ret v1
      ok (core.result.Result.Ok ret1, { self with engine := (some val2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, { self with engine := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, { self with engine := o1 })

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::multiply]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.multiply
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (crs1 : crs.Crs) (channel1 : channel.Channel) (coins1 : coins.Coins)
  (landed : channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × (prep.Prep E))
  := do
  let r ← toss.Tosses.open self.tosses channel1 landed 1#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o, o1) := core.option.Option.take self.engine
    let r1 ← error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← channel.Channel.round channel1
      let r2 ← coins.Coins.engine coins1 i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, val3) ←
          engineEngineInst.multiply val1 crs1 landed 1#usize val val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let (data, products) := val4
          ok (core.result.Result.Ok data,
            { self with engine := (some val3), products })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              error.Abort) residual
          ok (r4, { self with engine := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
        ok (r3, { self with engine := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, { self with engine := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::add_handed]: loop body 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.prep.Prep.add_handed_loop.body
  (start : Std.Usize) (handed : Slice moulin_core.field.Fp) (k : Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some place =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i ← place - first
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let i1 ← k + place
    let i2 ← i1 - start
    let f1 ← Slice.index_usize handed i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i3 ← place - first
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i3
    let v2 := index_mut_back f2
    let s1 := deref_mut_back v2
    ok (cont (iter1, s1))

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::add_handed]: loop 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop]
def _root_.moulin_mpc.prep.Prep.add_handed_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (start : Std.Usize) (handed : Slice moulin_core.field.Fp) (k : Std.Usize)
  (first : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1) => prep.Prep.add_handed_loop.body start handed k first
      iter1 s1)
    (iter, s)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::add_handed]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.add_handed
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (start : Std.Usize) («end» : Std.Usize) (handed : Slice moulin_core.field.Fp)
  (k : Std.Usize) :
  Result (prep.Prep E)
  := do
  let r ← layout.Layout.products self.layout
  let s ←
    prep.Prep.add_handed_loop { start, «end» } self.products start handed k
      r.start
  ok { self with products := s }

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::take_products]: loop body 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.prep.Prep.take_products_loop.body
  {E : Type} (engineEngineInst : engine.Engine E)
  (handed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : prep.Prep E) (k : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (prep.Prep E) ×
    Std.Usize) (prep.Prep E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) handed
    let s := alloc.vec.Vec.deref v
    let self1 ← prep.Prep.add_handed engineEngineInst self r1.start r2.end s k
    let r3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let r4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let i ← r3.end - r4.start
    let k1 ← k + i
    ok (cont (iter1, self1, k1))

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::take_products]: loop 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop]
def _root_.moulin_mpc.prep.Prep.take_products_loop
  {E : Type} (engineEngineInst : engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : prep.Prep E)
  (handed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize)) (k : Std.Usize) :
  Result (prep.Prep E)
  := do
  loop
    (fun (iter1, self1, k1) => prep.Prep.take_products_loop.body
      engineEngineInst handed held iter1 self1 k1)
    (iter, self, k)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::take_products]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.take_products
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (channel1 : channel.Channel) (landed : channel.Landed) («at» : Std.Usize) :
  Result ((core.result.Result Unit error.Abort) × (prep.Prep E))
  := do
  if channel1.is_party
  then
    let (o, o1) := core.option.Option.take self.engine
    let r ← error.due o
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let handed ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fp)
      let (r1, val1) ← engineEngineInst.projected val landed «at»
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s ← channel.Landed.impl.private landed «at»
        let (v, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) handed
        let v1 ←
          moulin_core.pack.read_into
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s v
        let i ← channel.Landed.senders landed «at»
        let held ← layout.Layout.held self.layout channel1.place i
        let i1 := alloc.vec.Vec.len held
        let handed1 := deref_mut_back v1
        let self1 ←
          prep.Prep.take_products_loop engineEngineInst
            { start := 0#usize, «end» := i1 }
            { self with engine := (some val1) } handed1 held 0#usize
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self1.products
        let s1 := alloc.vec.Vec.deref v2
        let v3 ←
          channel.Landed.values
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed «at»
        let s2 := alloc.vec.Vec.deref v3
        let p ← program.Program.take_products self1.program s1 s2
        let s3 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
            (alloc.vec.Vec.new moulin_core.field.Fp)
        ok (core.result.Result.Ok (),
          { self1 with program := p, products := s3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Abort) residual
        ok (r2, { self with engine := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r1, { self with engine := o1 })
  else
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.products
    let s := alloc.vec.Vec.deref v
    let v1 ←
      channel.Landed.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
        landed «at»
    let s1 := alloc.vec.Vec.deref v1
    let p ← program.Program.take_products self.program s s1
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fp)
    ok (core.result.Result.Ok (), { self with program := p, products := s2 })

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::pending]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.pending
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (channel1 : channel.Channel) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let shares ← program.Program.pending self.program
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← pads.pad_openings channel1 s
  let v1 := deref_mut_back1 s1
  ok (deref_mut_back v1)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::opening]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.opening
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (channel1 : channel.Channel) :
  Result channel.Round
  := do
  let shares ← prep.Prep.pending engineEngineInst self channel1
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let i := alloc.vec.Vec.len v
  let f ← wire.Field.values i
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let s := alloc.vec.Vec.deref v1
  let v2 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  channel.Round.new ret ret1

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::commit]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.commit
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (crs1 : crs.Crs) (channel1 : channel.Channel) (coins1 : coins.Coins)
  (landed : channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × (prep.Prep E))
  := do
  let r ← toss.Tosses.open self.tosses channel1 landed 2#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← toss.Coin.impl.sum val
    if channel1.is_party
    then
      let (o, o1) := core.option.Option.take self.engine
      let r1 ← error.due o
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i ← channel.Channel.round channel1
        let r2 ← coins.Coins.engine coins1 i
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r3, val3) ←
            engineEngineInst.commit val1 crs1 val self.program val2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let p ← program.Program.public self.layout
            ok (core.result.Result.Ok val4,
              { self with program := p, next_seed := a, engine := (some val3) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                error.Abort) residual
            ok (r4, { self with next_seed := a, engine := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              error.Abort) residual
          ok (r3, { self with next_seed := a, engine := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
        ok (r2, { self with next_seed := a, engine := o1 })
    else
      let p ← program.Program.public self.layout
      ok (core.result.Result.Ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
        { self with program := p, next_seed := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::respond]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.respond
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (channel1 : channel.Channel) (landed : channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × (prep.Prep E))
  := do
  let r ← toss.Tosses.open self.tosses channel1 landed 3#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o, o1) := core.option.Option.take self.engine
    let r1 ← error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (o2, o3) := core.option.Option.take self.first
      let r2 ← error.due o2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, val3) ← engineEngineInst.respond val1 val2 0#usize val
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          ok (core.result.Result.Ok val4,
            { self with engine := (some val3), first := o3 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              error.Abort) residual
          ok (r4, { self with engine := o1, first := o3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
        ok (r3, { self with engine := o1, first := o3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, { self with engine := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::check_at_signer]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.check_at_signer
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (round : Std.Usize) (crs1 : crs.Crs) (channel1 : channel.Channel)
  (landed : channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × (prep.Prep E))
  := do
  if round = 0#usize
  then
    let v ← toss.Tosses.opening self.tosses 2#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
        Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (core.result.Result.Ok ret, self)
  else
    if round = 2#usize
    then
      let v ← toss.Tosses.opening self.tosses 3#u8
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok ret, { self with first := (some landed) })
    else
      if round = 3#usize
      then prep.Prep.respond engineEngineInst self channel1 landed
      else
        let (o, o1) := core.option.Option.take self.engine
        let r ← error.due o
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r1 ← engineEngineInst.check val crs1 landed 0#usize
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (alloc.vec.Vec.new (alloc.vec.Vec
              Std.U8)), { self with engine := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                error.Abort) residual
            ok (r2, { self with engine := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              error.Abort) residual
          ok (r1, { self with engine := o1 })

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::final_check]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.final_check
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (round : Std.Usize) (crs1 : crs.Crs) (channel1 : channel.Channel)
  (coins1 : coins.Coins) (landed : channel.Landed) :
  Result ((core.result.Result channel.Round error.Abort) × (prep.Prep E) ×
    coins.Coins)
  := do
  let p ← program.Program.shed self.program
  if round = 1#usize
  then
    let (r, self1) ←
      prep.Prep.commit engineEngineInst { self with program := p } crs1
        channel1 coins1 landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let coins2 ← coins.Coins.erase coins1 coins.Key.Early
      let i := alloc.vec.Vec.len channel1.parties.signers
      let v ← rounds.final_check engineEngineInst round self1.layout i
      let r1 ← channel.Round.with_first v val
      ok (core.result.Result.Ok r1, self1, coins2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          channel.Round (core.convert.FromSame error.Abort) residual
      ok (r1, self1, coins1)
  else
    if channel1.is_party
    then
      let (r, self1) ←
        prep.Prep.check_at_signer engineEngineInst { self with program := p }
          round crs1 channel1 landed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i := alloc.vec.Vec.len channel1.parties.signers
        let v ← rounds.final_check engineEngineInst round self1.layout i
        let r1 ← channel.Round.with_first v val
        ok (core.result.Result.Ok r1, self1, coins1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            channel.Round (core.convert.FromSame error.Abort) residual
        ok (r1, self1, coins1)
    else
      let i := alloc.vec.Vec.len channel1.parties.signers
      let v ← rounds.final_check engineEngineInst round self.layout i
      let r ←
        channel.Round.with_first v (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      ok (core.result.Result.Ok r, { self with program := p }, coins1)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::shown]: loop body 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.prep.Prep.shown_loop.body
  (l : layout.Layout) (slots : Slice moulin_core.field.Fp) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (opened : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some place =>
    let b ← layout.Layout.impl.shown l place
    if b
    then
      let i1 ← place - i
      let f ← Slice.index_usize slots i1
      let opened1 ← alloc.vec.Vec.push opened f
      ok (cont (iter1, opened1))
    else ok (cont (iter1, opened))

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::shown]: loop 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop]
def _root_.moulin_mpc.prep.Prep.shown_loop
  (iter : core.ops.range.Range Std.Usize) (l : layout.Layout)
  (slots : Slice moulin_core.field.Fp) (i : Std.Usize)
  (opened : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, opened1) => prep.Prep.shown_loop.body l slots i iter1 opened1)
    (iter, opened)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::shown]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.shown
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (slots : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let products ← layout.Layout.products self.layout
  prep.Prep.shown_loop products self.layout slots products.start
    (alloc.vec.Vec.new moulin_core.field.Fp)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::handed]: loop body 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.prep.Prep.handed_loop.body
  (slots : Slice moulin_core.field.Fp)
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize)) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let i ← r1.start - start
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (core.ops.range.Range Std.Usize)) held r
    let i1 ← r2.end - start
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) slots { start := i, «end» := i1 }
    let values1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
        values s
    ok (cont (iter1, values1))

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::handed]: loop 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop]
def _root_.moulin_mpc.prep.Prep.handed_loop
  (iter : core.ops.range.Range Std.Usize) (slots : Slice moulin_core.field.Fp)
  (held : alloc.vec.Vec (core.ops.range.Range Std.Usize)) (start : Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => prep.Prep.handed_loop.body slots held start iter1
      values1)
    (iter, values)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::handed]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.handed
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (slots : Slice moulin_core.field.Fp) (signer : Std.Usize)
  (signers : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let held ← layout.Layout.held self.layout signer signers
  let r ← layout.Layout.products self.layout
  let i := alloc.vec.Vec.len held
  prep.Prep.handed_loop { start := 0#usize, «end» := i } slots held r.start
    (alloc.vec.Vec.new moulin_core.field.Fp)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::hand_out]: loop body 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.prep.Prep.hand_out_loop.body
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (signers : Std.Usize) (slots : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some signer =>
    let s := alloc.vec.Vec.deref slots
    let v ← prep.Prep.handed engineEngineInst self s signer signers
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::hand_out]: loop 0:
    Source: 'moulin/mpc/src/prep.rs' -/
@[rust_loop]
def _root_.moulin_mpc.prep.Prep.hand_out_loop
  {E : Type} (engineEngineInst : engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : prep.Prep E)
  (signers : Std.Usize) (slots : alloc.vec.Vec moulin_core.field.Fp)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => prep.Prep.hand_out_loop.body engineEngineInst self
      signers slots iter1 out1)
    (iter, out)

/-- [moulin_mpc::prep::{moulin_mpc::prep::Prep<E>}::hand_out]:
    Source: 'moulin/mpc/src/prep.rs' -/
def _root_.moulin_mpc.prep.Prep.hand_out
  {E : Type} (engineEngineInst : engine.Engine E) (self : prep.Prep E)
  (signers : Std.Usize) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let b ← core.slice.Slice.is_empty sums
  if b
  then ok (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp))
  else
    let slots ← engineEngineInst.slots signers sums
    let s := alloc.vec.Vec.deref slots
    let v ← prep.Prep.shown engineEngineInst self s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array (alloc.vec.Vec
        moulin_core.field.Fp) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    prep.Prep.hand_out_loop engineEngineInst
      { start := 0#usize, «end» := signers } self signers slots ret

end moulin_mpc
