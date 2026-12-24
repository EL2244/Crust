-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.Batch
import Rust.OutsideTables.Funs.Hand
import Rust.OutsideTables.Funs.Key
import Rust.OutsideTables.Funs.Order
import Rust.OutsideTables.Funs.Pairs
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::helper::STACK]
    Source: 'outside-tables/src/helper.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.helper.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [outside_tables::helper::{outside_tables::helper::Helper}::new]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.new
  (share : key.Share) (keys : seed_engine.keys.Keys) (pairs1 : pairs.Pairs) :
  Result (core.result.Result helper.Helper seed_engine.Abort)
  := do
  let b ← profile.Profile.fits share.record.profile keys.terms
  if b
  then
    let b1 ← key.Share.fits share keys pairs1
    if b1
    then
      let layer ← pairs.Pairs.layer pairs1 share.record.kid
      let a := Array.repeat 2#usize 0#u64
      ok (core.result.Result.Ok
        {
          share,
          keys,
          layer,
          salt := none,
          drawn := (alloc.vec.Vec.new Std.U8),
          work := none,
          used := a,
          without := 0#u64
        })
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::helper::{outside_tables::helper::Helper}::record]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.record (self : helper.Helper) : Result key.Record := do
  ok self.share.record

/-- [outside_tables::helper::{outside_tables::helper::Helper}::used]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.impl.used
  (self : helper.Helper) : Result (Array Std.U64 2#usize) := do
  ok self.used

/-- [outside_tables::helper::{outside_tables::helper::Helper}::enrol]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.enrol
  (self : helper.Helper) (signers : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let b ← profile.Profile.admits self.share.record.profile signers
  if b
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.layer
    let s := alloc.vec.Vec.deref v
    let v1 ← hand.enrol self.share s signers
    ok (core.result.Result.Ok v1)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::helper::{outside_tables::helper::Helper}::salt]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.impl.salt
  (self : helper.Helper) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    helper.Helper)
  := do
  let b := core.option.Option.is_some self.work
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let salt ← seed_engine.name.Salt.draw self.keys self.share.record.kid fresh
    let a ← seed_engine.name.Salt.impl.bytes salt
    let s ← lift (Array.to_slice a)
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let b1 ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 out self.drawn
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Used, self)
    else
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 out
      ok (core.result.Result.Ok out,
        { self with salt := (some salt), drawn := v })

/-- [outside_tables::helper::{outside_tables::helper::Helper}::join]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.join
  (self : helper.Helper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    helper.Helper)
  := do
  let b := core.option.Option.is_none self.work
  match self.salt with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some salt =>
    if b
    then
      let r ← seed_engine.name.Request.decode request
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← seed_engine.name.Request.admits val self.keys salt
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s := alloc.vec.Vec.deref val.body
          let r2 ← order.Order.decode self.share.record.profile s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i ← frazil.profile.Profile.all self.share.record.profile.inner
            if val.preparers != i
            then ok (core.result.Result.Err seed_engine.Abort.Order, self)
            else
              let (o, o1) := core.option.Option.take self.salt
              match o with
              | none =>
                ok (core.result.Result.Err seed_engine.Abort.Order,
                  { self with salt := o1 })
              | some salt1 =>
                let r3 ←
                  batch.Batch.start self.share self.keys salt1 (val, val1)
                    self.without
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let (batch1, out) := val2
                  let i1 ← Array.index_usize self.used 0#usize
                  let i2 ← i1 + 1#u64
                  let i3 ← Array.index_usize self.used 1#usize
                  let i4 ← Array.index_usize val1.counts 0#usize
                  let i5 ← lift (UScalar.cast .U64 i4)
                  let i6 ← i3 + i5
                  ok (core.result.Result.Ok out,
                    {
                      self
                        with
                        salt := o1,
                        work := (some batch1),
                        used := (Array.make 2#usize [ i2, i6 ])
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r4, { self with salt := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r3, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, self)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [outside_tables::helper::{outside_tables::helper::Helper}::waits_for_verdict]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.waits_for_verdict (self : helper.Helper) : Result Bool := do
  match self.work with
  | none => ok false
  | some batch1 => batch.Batch.waits_for_verdict batch1

/-- [outside_tables::helper::{outside_tables::helper::Helper}::step]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.step
  (self : helper.Helper) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    helper.Helper)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some batch1 =>
    let (out, batch2) ← batch.Batch.step batch1 self.share self.keys reply
    let b ← core.result.Result.is_err out
    if b
    then ok (out, { self with work := none })
    else ok (out, { self with work := (some batch2) })

/-- [outside_tables::helper::{outside_tables::helper::Helper}::verdict]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.verdict
  (self : helper.Helper) (fresh : Array Std.U8 48#usize) (reply : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    helper.Helper)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some batch1 =>
    let r ← batch.Batch.finish batch1 self.share reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.layer
      let s := alloc.vec.Vec.deref v
      let v1 ← hand.send self.share s val fresh self.without
      ok (core.result.Result.Ok v1, { self with work := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, { self with work := o1 })

/-- [outside_tables::helper::{outside_tables::helper::Helper}::abandon]:
    Source: 'outside-tables/src/helper.rs' -/
def _root_.outside_tables.helper.Helper.abandon (self : helper.Helper) : Result helper.Helper := do
  ok { self with salt := none, work := none }

end outside_tables
