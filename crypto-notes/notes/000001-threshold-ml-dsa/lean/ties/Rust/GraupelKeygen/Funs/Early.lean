-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Claims
import Rust.GraupelKeygen.Funs.Draws
import Rust.GraupelKeygen.Funs.Layout
import Rust.GraupelKeygen.Funs.Placement
import Rust.GraupelKeygen.Funs.Program
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::early::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, graupel_keygen::early::Checked, ()> for graupel_keygen::early::Early<E>}::coordinator_result]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.coordinator_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (early.Early E))
  := do
  ok (core.result.Result.Ok (), self)

/-- [graupel_keygen::early::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, graupel_keygen::early::Checked, ()> for graupel_keygen::early::Early<E>}::party_result]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.party_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) :
  Result ((core.result.Result early.Checked moulin_mpc.error.Abort) ×
    (early.Early E))
  := do
  let r ←
    moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn
      self.channel.is_party
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.rows
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let c ← moulin_mpc.coins.Coins.none
      let (coins, c1) := core.mem.replace self.coins c
      let c2 ← moulin_mpc.channel.Channel.kept self.channel
      let (o2, o3) := core.option.Option.take self.masks
      ok (core.result.Result.Ok
        { channel := c2, coins, rows := val, masks := o2 },
        { self with coins := c1, rows := o1, masks := o3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          early.Checked (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r2, { self with rows := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        early.Checked (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [graupel_keygen::early::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, graupel_keygen::early::Checked, ()> for graupel_keygen::early::Early<E>}::hand_out]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.hand_out
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len self.committee.keys
  moulin_mpc.prep.Prep.hand_out moulin_mpcengineEngineInst self.prep i sums

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::final_check]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.final_check
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (round : Std.Usize) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (early.Early E))
  := do
  let (r, p, c) ←
    moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst self.prep round
      crs self.channel self.coins landed
  ok (r,
    { self with phase := (early.Phase.FinalCheck round), coins := c, prep := p
    })

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::run_program]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.run_program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (early.Early E))
  := do
  let (o, o1) := core.option.Option.take self.program
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1, p) ← program.Secrets.stage val self.prep.program
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      if val2
      then
        let r2 ←
          moulin_mpc.prep.Prep.opening moulin_mpcengineEngineInst
            { self.prep with program := p } self.channel
        ok (core.result.Result.Ok r2,
          {
            self
              with
              phase := early.Phase.Program,
              prep := { self.prep with program := p },
              program := (some val1)
          })
      else
        if self.channel.is_party
        then
          let p1 ← program.Secrets.keep val1 p
          let i ← lift (UScalar.cast .Usize self.committee.threshold)
          if self.channel.place < i
          then
            let v ← claims.digit_counts
            let s := alloc.vec.Vec.deref v
            let r2 ←
              draws.masks
                moulin_mpc.coins.Coins.Insts.Graupel_keygenDrawsStreams
                self.coins s
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              early.Early.final_check moulin_mpcengineEngineInst
                {
                  self
                    with
                    prep := { self.prep with program := p },
                    program := o1,
                    rows := (some p1),
                    masks := (some val3)
                } 0#usize crs landed
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  moulin_mpc.channel.Round (core.convert.FromSame
                  moulin_mpc.error.Abort) residual
              ok (r3,
                {
                  self
                    with
                    prep := { self.prep with program := p },
                    program := o1,
                    rows := (some p1)
                })
          else
            early.Early.final_check moulin_mpcengineEngineInst
              {
                self
                  with
                  prep := { self.prep with program := p },
                  program := o1,
                  rows := (some p1)
              } 0#usize crs landed
        else
          early.Early.final_check moulin_mpcengineEngineInst
            { self with prep := { self.prep with program := p }, program := o1
            } 0#usize crs landed
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r2,
        { self with prep := { self.prep with program := p }, program := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with program := o1 })

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::engine_round]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.engine_round
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (before : alloc.vec.Vec moulin_mpc.wire.Field)
  (step : moulin_mpc.engine.Step) (after : alloc.vec.Vec moulin_mpc.wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result moulin_mpc.channel.Round
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let i := alloc.vec.Vec.len self.committee.keys
  let fields ←
    moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i after
  moulin_mpc.channel.Round.with_first fields data

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::multiply]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.multiply
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (early.Early E))
  := do
  if self.channel.is_party
  then
    let (r, p) ←
      moulin_mpc.prep.Prep.multiply moulin_mpcengineEngineInst self.prep crs
        self.channel self.coins landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ←
        early.Early.engine_round moulin_mpcengineEngineInst
          { self with phase := early.Phase.Products, prep := p }
          (alloc.vec.Vec.new moulin_mpc.wire.Field)
          moulin_mpc.engine.Step.Multiply (alloc.vec.Vec.new
          moulin_mpc.wire.Field) val
      ok (core.result.Result.Ok r1,
        { self with phase := early.Phase.Products, prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, { self with prep := p })
  else
    let r ←
      early.Early.engine_round moulin_mpcengineEngineInst
        { self with phase := early.Phase.Products } (alloc.vec.Vec.new
        moulin_mpc.wire.Field) moulin_mpc.engine.Step.Multiply
        (alloc.vec.Vec.new moulin_mpc.wire.Field) (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r, { self with phase := early.Phase.Products })

/-- [graupel_keygen::early::in_order]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.in_order
  (first : Bool) (a : Slice Std.U8) (b : Slice Std.U8) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  if first
  then ok (a, b)
  else ok (b, a)

/-- [graupel_keygen::early::CAPSULE]
    Source: 'graupel/keygen/src/early.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.early.CAPSULE : Std.Usize := 1568#usize

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::set_key]: loop body 0:
    Source: 'graupel/keygen/src/early.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.early.Early.set_key_loop.body
  (part : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (key : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) part
    let i1 ← Array.index_usize a i
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i2 ^^^ i1)
    let a2 ← Array.update a1 i i3
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::set_key]: loop 0:
    Source: 'graupel/keygen/src/early.rs' -/
@[rust_loop]
def _root_.graupel_keygen.early.Early.set_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (key : zeroize.Zeroizing (Array Std.U8 32#usize))
  (part : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, key1) => early.Early.set_key_loop.body part iter1 key1)
    (iter, key)

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::set_key]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.set_key
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E)
  (so_far : core.result.Result Unit moulin_mpc.error.Abort)
  (committee : Array Std.U8 64#usize) (k : Std.Usize) (other : Std.Usize)
  (came : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (early.Early E))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch so_far
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← early.CAPSULE * k
    let i1 ← k + 1#usize
    let i2 ← early.CAPSULE * i1
    let sent ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.capsules { start := i, «end» := i2 }
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.kem_seed
    let o ← ext.decapsulate a came
    match o with
    | none => ok (core.result.Result.Err moulin_mpc.error.Abort.KemKey, self)
    | some theirs =>
      let (low, high) ← early.in_order (self.channel.place < other) sent came
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) self.secrets
      let i3 ← 32#usize * k
      let i4 ← k + 1#usize
      let i5 ← 32#usize * i4
      let ours ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i3, «end» := i5 }
      let i6 ← self.channel.place + 1#usize
      let i7 ← other + 1#usize
      let key ← hash.pair_key_half ours i6 i7 committee low high
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) theirs
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let i8 ← other + 1#usize
      let i9 ← self.channel.place + 1#usize
      let part ← hash.pair_key_half s i8 i9 committee low high
      let key1 ←
        early.Early.set_key_loop
          { start := 0#usize, «end» := moulin_mpc.channel.PAIR_KEY } key part
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) key1
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let c ← moulin_mpc.channel.Channel.set_key self.channel other s1
      ok (core.result.Result.Ok (), { self with channel := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r, self)

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::set_keys]: loop body 0:
    Source: 'graupel/keygen/src/early.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.early.Early.set_keys_loop.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (got : Slice Std.U8) (others : alloc.vec.Vec Std.Usize)
  (committee : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : early.Early E)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (early.Early E) ×
    (core.result.Result Unit moulin_mpc.error.Abort)) ((early.Early E) ×
    (core.result.Result Unit moulin_mpc.error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, done1))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let i1 ← early.CAPSULE * k
    let i2 ← k + 1#usize
    let i3 ← early.CAPSULE * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) got { start := i1, «end» := i3 }
    let (done2, self1) ←
      early.Early.set_key moulin_mpcengineEngineInst self done1 committee k i s
    ok (cont (iter1, self1, done2))

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::set_keys]: loop 0:
    Source: 'graupel/keygen/src/early.rs' -/
@[rust_loop]
def _root_.graupel_keygen.early.Early.set_keys_loop
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : early.Early E)
  (got : Slice Std.U8) (others : alloc.vec.Vec Std.Usize)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort)
  (committee : Array Std.U8 64#usize) :
  Result ((early.Early E) × (core.result.Result Unit moulin_mpc.error.Abort))
  := do
  loop
    (fun (iter1, self1, done2) => early.Early.set_keys_loop.body
      moulin_mpcengineEngineInst got others committee iter1 self1 done2)
    (iter, self, done1)

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::set_keys]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.set_keys
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (got : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (early.Early E))
  := do
  let others ←
    moulin_mpc.parties.Parties.keyed self.channel.parties self.channel.place
  let committee ← graupel_reshare.Committee.hash self.committee
  let i := alloc.vec.Vec.len others
  let (self1, done1) ←
    early.Early.set_keys_loop moulin_mpcengineEngineInst
      { start := 0#usize, «end» := i } self got others (core.result.Result.Ok
      ()) committee
  let cf ← core.result.Result.Insts.CoreOpsTry.branch done1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
    let a := Array.repeat 64#usize 0#u8
    let s1 ← lift (Array.to_slice a)
    let z ← graupel.key.held 64#usize s1
    ok (core.result.Result.Ok (), { self1 with kem_seed := z, secrets := s })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r, self1)

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::key]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.key
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (early.Early E))
  := do
  let t ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 0#usize
  if self.channel.is_party
  then
    let i ← moulin_mpc.channel.Landed.count landed
    let i1 ← i - 1#usize
    let s ← moulin_mpc.channel.Landed.impl.private landed i1
    let (r, self1) ←
      early.Early.set_keys moulin_mpcengineEngineInst
        { self with prep := { self.prep with tosses := t } } s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.key moulin_mpcengineEngineInst self1.prep
          self1.channel self1.coins landed 1#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let f ← moulin_mpc.rounds.toss 1#u8
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
            moulin_mpc.wire.Field 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let r2 ←
          early.Early.engine_round moulin_mpcengineEngineInst
            { self1 with phase := early.Phase.Key, prep := p } ret
            moulin_mpc.engine.Step.JointKey (alloc.vec.Vec.new
            moulin_mpc.wire.Field) val
        ok (core.result.Result.Ok r2,
          { self1 with phase := early.Phase.Key, prep := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self1 with prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  else
    let f ← moulin_mpc.rounds.toss 1#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ←
      early.Early.engine_round moulin_mpcengineEngineInst
        {
          self
            with
            phase := early.Phase.Key, prep := { self.prep with tosses := t }
        } ret moulin_mpc.engine.Step.JointKey (alloc.vec.Vec.new
        moulin_mpc.wire.Field) (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      {
        self
          with
          phase := early.Phase.Key, prep := { self.prep with tosses := t }
      })

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::encapsulate_to]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.encapsulate_to
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E)
  (so_far : core.result.Result Unit moulin_mpc.error.Abort) (other : Std.Usize)
  :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (early.Early E))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch so_far
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
    let i ← lift (UScalar.cast .U16 other)
    let i1 ← i + 1#u16
    let r ← moulin_mpc.coins.Coins.impl.early self.coins s i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (a, _) ← moulin_core.hash.Stream.bytes 32#usize val
      let random ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.committee.keys other
      let s1 := alloc.vec.Vec.deref v
      let a1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) random
      let o ← ext.encapsulate s1 a1
      match o with
      | none => ok (core.result.Result.Err moulin_mpc.error.Abort.KemKey, self)
      | some p =>
        let (capsule, secret) := p
        let s2 := alloc.vec.Vec.deref capsule
        let v1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.capsules s2
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) secret
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
        let s4 ←
          moulin_core.secret.SecretVec.extend_from_slice
            U8.Insts.ZeroizeDefaultIsZeroes self.secrets s3
        ok (core.result.Result.Ok (),
          { self with capsules := v1, secrets := s4 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r, self)

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::encapsulate]: loop body 0:
    Source: 'graupel/keygen/src/early.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.early.Early.encapsulate_loop.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : early.Early E)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (early.Early E) ×
    (core.result.Result Unit moulin_mpc.error.Abort)) ((core.result.Result Unit
    moulin_mpc.error.Abort) × (early.Early E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (done1, self))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let (done2, self1) ←
      early.Early.encapsulate_to moulin_mpcengineEngineInst self done1 i
    ok (cont (iter1, self1, done2))

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::encapsulate]: loop 0:
    Source: 'graupel/keygen/src/early.rs' -/
@[rust_loop]
def _root_.graupel_keygen.early.Early.encapsulate_loop
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : early.Early E)
  (others : alloc.vec.Vec Std.Usize)
  (done1 : core.result.Result Unit moulin_mpc.error.Abort) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (early.Early E))
  := do
  loop
    (fun (iter1, self1, done2) => early.Early.encapsulate_loop.body
      moulin_mpcengineEngineInst others iter1 self1 done2)
    (iter, self, done1)

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::encapsulate]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.encapsulate
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (early.Early E))
  := do
  let others ←
    moulin_mpc.parties.Parties.keyed self.channel.parties self.channel.place
  let i := alloc.vec.Vec.len others
  early.Early.encapsulate_loop moulin_mpcengineEngineInst
    { start := 0#usize, «end» := i } self others (core.result.Result.Ok ())

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::upload]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.upload
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (crs : moulin_mpc.crs.Crs) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (early.Early E))
  := do
  if self.channel.is_party
  then
    let c ← moulin_mpc.coins.Coins.derive self.coins self.channel.sid
    let (r, self1) ←
      early.Early.encapsulate moulin_mpcengineEngineInst
        { self with coins := c }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.upload moulin_mpcengineEngineInst self1.prep crs
          self1.channel self1.coins
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self1.capsules
        let val1 ← alloc.vec.Vec.push val v
        let v1 ← moulin_core.pack.Vector.bytes early.CAPSULE
        let s ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
        let capsules ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s
        let f ← moulin_mpc.rounds.commitments 3#usize
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
            moulin_mpc.wire.Field 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let y1 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ capsules ] : Array
            moulin_mpc.wire.Field 1#usize))
        let ret1 := alloc.slice.Slice.into_vec y1
        let r2 ←
          early.Early.engine_round moulin_mpcengineEngineInst
            { self1 with phase := early.Phase.Upload, prep := p } ret
            moulin_mpc.engine.Step.Upload ret1 val1
        ok (core.result.Result.Ok r2,
          { self1 with phase := early.Phase.Upload, prep := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self1 with prep := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self1)
  else
    let v ← moulin_core.pack.Vector.bytes early.CAPSULE
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let capsules ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s
    let f ← moulin_mpc.rounds.commitments 3#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ capsules ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    let r ←
      early.Early.engine_round moulin_mpcengineEngineInst
        { self with phase := early.Phase.Upload } ret
        moulin_mpc.engine.Step.Upload ret1 (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    ok (core.result.Result.Ok r, { self with phase := early.Phase.Upload })

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::served_by]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.served_by
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (crs : moulin_mpc.crs.Crs) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.channel.parties.signers
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  moulin_mpc.crs.Crs.holds crs none s l

/-- [graupel_keygen::early::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, graupel_keygen::early::Checked, ()> for graupel_keygen::early::Early<E>}::step]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (early.Early E))
  := do
  let b ← early.Early.served_by moulin_mpcengineEngineInst self crs
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self.phase with
    | early.Phase.Nonces =>
      let (r1, self1) ← early.Early.upload moulin_mpcengineEngineInst self crs
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | early.Phase.Upload =>
      let (r1, self1) ← early.Early.key moulin_mpcengineEngineInst self landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | early.Phase.Key =>
      let (r1, self1) ←
        early.Early.multiply moulin_mpcengineEngineInst self crs landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | early.Phase.Products =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.take_products moulin_mpcengineEngineInst 
          self.prep self.channel landed 0#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, p1) ← program.Secrets.new p.program self.placement
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r3, self1) ←
            early.Early.run_program moulin_mpcengineEngineInst
              {
                self
                  with
                  prep := { p with program := p1 }, program := (some val)
              } crs landed
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val1),
              self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                moulin_mpc.session.Next (core.convert.FromSame
                moulin_mpc.error.Abort) residual
            ok (r4, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r3, { self with prep := { p with program := p1 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, { self with prep := p })
    | early.Phase.Program =>
      let v ←
        moulin_mpc.channel.Landed.values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
      let s := alloc.vec.Vec.deref v
      let p ← moulin_mpc.program.Program.receive self.prep.program s
      let (r1, self1) ←
        early.Early.run_program moulin_mpcengineEngineInst
          { self with prep := { self.prep with program := p } } crs landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | early.Phase.FinalCheck round =>
      let i ← round + 1#usize
      if i = moulin_mpc.prep.CHECK_ROUNDS
      then ok (core.result.Result.Ok moulin_mpc.session.Next.Done, self)
      else
        let i1 ← round + 1#usize
        let (r1, self1) ←
          early.Early.final_check moulin_mpcengineEngineInst self i1 crs landed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [graupel_keygen::early::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, graupel_keygen::early::Checked, ()> for graupel_keygen::early::Early<E>}::channel]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.channel
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : early.Early E) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    early.Early E))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [graupel_keygen::early::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, graupel_keygen::early::Checked, ()> for graupel_keygen::early::Early<E>}]
    Source: 'graupel/keygen/src/early.rs' -/
@[reducible]
def _root_.graupel_keygen.early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple {E : Type}
  (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E) :
  moulin_mpc.session.Session (early.Early E) moulin_mpc.crs.Crs early.Checked
  Unit := {
  channel := early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.channel
    moulin_mpcengineEngineInst
  served := moulin_mpc.session.Session.served.default early.Checked Unit
  step := early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.step
    moulin_mpcengineEngineInst
  hand_out :=
    early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.hand_out
    moulin_mpcengineEngineInst
  party_result :=
    early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.party_result
    moulin_mpcengineEngineInst
  coordinator_result :=
    early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.coordinator_result
    moulin_mpcengineEngineInst
}

/-- [graupel_keygen::early::{graupel_keygen::early::Early<E>}::new]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.Early.new
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (channel : moulin_mpc.channel.Channel)
  (committee : graupel_reshare.Committee) (coins : moulin_mpc.coins.Coins)
  (kem_seed : Array Std.U8 64#usize) :
  Result (early.Early E)
  := do
  let placement1 ← layout.placement
  let c ← graupel_reshare.Committee.Insts.CoreCloneClone.clone committee
  let l ← placement.Placement.impl.layout placement1
  let p ← moulin_mpc.prep.Prep.new moulin_mpcengineEngineInst l
  let s ← lift (Array.to_slice kem_seed)
  let z ← graupel.key.held 64#usize s
  let i := alloc.vec.Vec.len committee.keys
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  ok
    {
      channel,
      phase := early.Phase.Nonces,
      committee := c,
      placement := placement1,
      coins,
      kem_seed := z,
      capsules := (alloc.vec.Vec.new Std.U8),
      secrets := s1,
      prep := p,
      program := none,
      rows := none,
      masks := none
    }

/-- [graupel_keygen::early::DESIGN]
    Source: 'graupel/keygen/src/early.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.early.DESIGN : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 49#u8
    ]

/-- [graupel_keygen::early::task_of]:
    Source: 'graupel/keygen/src/early.rs' -/
def _root_.graupel_keygen.early.task_of
  (committee : graupel_reshare.Committee) : Result moulin_mpc.task.Task := do
  let i := alloc.vec.Vec.len committee.keys
  let signers ← claims.numbers i
  let a ← graupel_reshare.Committee.hash committee
  ok
    {
      design := early.DESIGN,
      kind := moulin_mpc.task.Kind.KeyGen,
      attempts := 0#u8,
      committee := a,
      signers,
      «name» := none,
      resharing := none
    }

end graupel_keygen
