-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Answer
import Rust.Serac.Funs.Attempts
import Rust.Serac.Funs.CoreSrcArrayEquality
import Rust.Serac.Funs.Deposits
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.Kits
import Rust.Serac.Funs.Noise
import Rust.Serac.Funs.Nonces
import Rust.Serac.Funs.Order
import Rust.Serac.Funs.Pool
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Release
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.Sealed
import Rust.Serac.Funs.Sign
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::party::MOST_ENTRIES]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.MOST_ENTRIES : Std.Usize := 256#usize

/-- [serac::party::CLOSE]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.CLOSE : Std.U8 := 3#u8

/-- [serac::party::ENTRY]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.ENTRY : Std.Usize := 10#usize

/-- [serac::party::NEXT]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.NEXT : Std.U8 := 2#u8

/-- [serac::party::REPLY]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.REPLY : Std.U8 := 1#u8

/-- [serac::party::MOST_DROPPED]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.MOST_DROPPED : Std.Usize := 2048#usize

/-- [serac::party::MOST_HELD]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.MOST_HELD : Std.Usize := 8192#usize

/-- [serac::party::digests]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.digests
  (group : key.Group) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  := do
  let o ← mldsa.hash.mu group.tr ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len ctx
    let i1 ← lift (UScalar.cast .U8 i)
    let s ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, i1 ]))
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, ctx, message ]))
    let a ← seed_engine.hash.digest (Rust.toStr "serac/message") s1
    ok (some (a, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)) residual

/-- [serac::party::START]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible] def _root_.serac.party.START : Std.U8 := 0#u8

/-- [serac::party::STACK]
    Source: 'serac/src/party.rs' -/
@[global_simps, irreducible]
def _root_.serac.party.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [serac::party::{serac::party::Approval}::new]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Approval.new
  (group : key.Group) (signers : Std.U32) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Option party.Approval)
  := do
  let o ← party.digests group ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (message1, mu) := val
    ok (some
      { key := (group.kid, group.tr), signers, message := message1, mu })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Approval residual

/-- [serac::party::room]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.room
  (task : order.Task) (stages : Std.Usize) : Result Std.Usize := do
  match task with
  | order.Task.Attempts _ names =>
    let i := alloc.vec.Vec.len names
    let i1 ← 1#usize + stages
    i * i1
  | order.Task.Nonces count _ => ok count
  | order.Task.Kits count =>
    SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add count 1#usize

/-- [serac::party::{serac::party::Party}::new]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.new
  (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result (core.result.Result party.Party seed_engine.Abort)
  := do
  let b ← profile.Profile.valid share.group.profile
  if b
  then
    let b1 ← key.Share.fits share keys
    if b1
    then
      let limits ← view.Limits.new share.group.profile
      let noise1 ← noise.Noise.new share.group.profile
      let limits1 ← sealed.Limits.of limits share.group
      let v ← sign.layer keys share.group.kid
      let layer ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) v
      let pool1 ← pool.Pool.Insts.CoreDefaultDefault.default
      ok (core.result.Result.Ok
        {
          share,
          keys,
          layer,
          limits := limits1,
          noise := noise1,
          salt := none,
          last := none,
          work := none,
          pool := pool1,
          used := (0#u64, 0#u64),
          batches := 0#u64,
          admitted := (alloc.vec.Vec.new Std.U32)
        })
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::party::{serac::party::Party}::admit_signers]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.admit_signers
  (self : party.Party) (sets : Slice Std.U32) : Result party.Party := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 sets
  ok { self with admitted := v }

/-- [serac::party::{serac::party::Party}::group]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.group (self : party.Party) : Result key.Group := do
  ok self.share.group

/-- [serac::party::{serac::party::Party}::held]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.held
  (self : party.Party) : Result (Std.Usize × Std.Usize × Std.Usize) := do
  let i := alloc.vec.Vec.len self.pool.items
  let i1 := alloc.vec.Vec.len self.pool.kits
  let i2 := alloc.vec.Vec.len self.pool.pools
  let i3 ← i1 + i2
  let i4 := alloc.vec.Vec.len self.pool.attempts
  ok (i, i3, i4)

/-- [serac::party::{serac::party::Party}::used]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.impl.used
  (self : party.Party) : Result (Std.U64 × Std.U64) := do
  ok self.used

/-- [serac::party::{serac::party::Party}::batches]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.impl.batches (self : party.Party) : Result Std.U64 := do
  ok self.batches

/-- [serac::party::{serac::party::Party}::held_bytes]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.held_bytes (self : party.Party) : Result Std.Usize := do
  let s ← nunatak_cores.profile.Profile.small self.share.group.profile.cores
  let i ← self.share.group.profile.cores.middle + 4#usize
  pool.Pool.bytes self.pool s.m i

/-- [serac::party::{serac::party::Party}::gave]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.gave
  (self : party.Party) (salt : Array Std.U8 64#usize) : Result Bool := do
  match self.last with
  | none => ok false
  | some last =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 last salt

/-- [serac::party::{serac::party::Party}::salt]: loop body 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop_body]
def _root_.serac.party.Party.impl.salt_loop.body
  (dropped : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (p : pool.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Pool) pool.Pool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← 10#usize * i
    let i2 ← i1 + 8#usize
    let i3 ← Slice.index_usize dropped i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← 10#usize * i
    let i6 ← i5 + 9#usize
    let i7 ← Slice.index_usize dropped i6
    let i8 ← lift (UScalar.cast .Usize i7)
    let i9 ← 256#usize * i8
    let index ← i4 + i9
    let i10 ← 10#usize * i
    let i11 ← 10#usize * i
    let i12 ← i11 + 8#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) dropped { start := i10, «end» := i12 }
    let p1 ← pool.Pool.drop_named p s index
    ok (cont (iter1, p1))

/-- [serac::party::{serac::party::Party}::salt]: loop 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop]
def _root_.serac.party.Party.impl.salt_loop
  (iter : core.ops.range.Range Std.Usize) (p : pool.Pool)
  (dropped : Slice Std.U8) :
  Result pool.Pool
  := do
  loop
    (fun (iter1, p1) => party.Party.impl.salt_loop.body dropped iter1 p1)
    (iter, p)

/-- [serac::party::{serac::party::Party}::salt]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.impl.salt
  (self : party.Party) (fresh : Array Std.U8 64#usize) (dropped : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b := core.option.Option.is_some self.work
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let i := Slice.len dropped
    let b1 ← core.num.Usize.is_multiple_of i 10#usize
    if b1
    then
      let i1 := Slice.len dropped
      let i2 ← 10#usize * party.MOST_DROPPED
      if i1 > i2
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
      else
        let i3 := Slice.len dropped
        let i4 ← i3 / 10#usize
        let p ←
          party.Party.impl.salt_loop { start := 0#usize, «end» := i4 }
            self.pool dropped
        let salt ←
          seed_engine.name.Salt.draw self.keys self.share.group.kid fresh
        let b2 ← seed_engine.sealed.Keys.sealed self.keys
        let a ← seed_engine.name.Salt.impl.bytes salt
        let b3 ← party.Party.gave { self with pool := p } a
        if (¬ b2) && b3
        then
          ok (core.result.Result.Err seed_engine.Abort.Used,
            { self with pool := p })
        else
          let b4 ← seed_engine.sealed.Keys.sealed self.keys
          if b4
          then
            let (r, k) ←
              seed_engine.name.Salt.sealed self.keys self.share.group.kid
                self.share.keys fresh
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let out ← seed_engine.name.Salt.impl.bytes val
              let s ← lift (Array.to_slice out)
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
              ok (core.result.Result.Ok v,
                {
                  self
                    with
                    keys := k,
                    salt := (some val),
                    last := (some out),
                    pool := p
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, { self with keys := k, pool := p })
          else
            let out ← seed_engine.name.Salt.impl.bytes salt
            let s ← lift (Array.to_slice out)
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            ok (core.result.Result.Ok v,
              { self with salt := (some salt), last := (some out), pool := p })
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [serac::party::{serac::party::Party}::holds_pool]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.holds_pool
  (self : party.Party) (pool1 : Option (Array Std.U8 64#usize))
  (signers : Std.U32) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let first ←
    profile.Kind.Insts.CoreCmpPartialEqKind.eq self.share.group.profile.kind
      profile.Kind.First
  match pool1 with
  | none =>
    if first
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else ok (core.result.Result.Ok ())
  | some pool2 =>
    if first
    then
      let o ← pool.Pool.pool self.pool pool2
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Used)
      | some «at» =>
        let (_, i, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × Std.U32 × items.Blinds)) self.pool.pools «at»
        if i = signers
        then ok (core.result.Result.Ok ())
        else ok (core.result.Result.Err seed_engine.Abort.Used)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::party::{serac::party::Party}::places]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.places
  (self : party.Party) (order1 : order.Order) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) seed_engine.Abort)
  := do
  match order1.task with
  | order.Task.Attempts turn names =>
    if turn >= self.share.group.profile.t
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let s := alloc.vec.Vec.deref names
      pool.Pool.admits self.pool self.limits s order1.signers self.share.me
  | order.Task.Nonces _ pool1 =>
    let r ← party.Party.holds_pool self pool1 order1.signers
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.Usize))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.Usize) (core.convert.FromSame seed_engine.Abort)
        residual
  | order.Task.Kits _ =>
    ok (core.result.Result.Ok (alloc.vec.Vec.new Std.Usize))

/-- [serac::party::{serac::party::Party}::admit]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.admit
  (self : party.Party) (bytes : Slice Std.U8) :
  Result (core.result.Result (seed_engine.name.Request × order.Order ×
    (alloc.vec.Vec Std.Usize)) seed_engine.Abort)
  := do
  match self.salt with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some salt =>
    let b := core.option.Option.is_some self.work
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let r ← seed_engine.name.Request.decode bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← seed_engine.name.Request.admits val self.keys salt
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s := alloc.vec.Vec.deref val.body
          let r2 ← order.Order.decode self.share.group.profile s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let o ←
              profile.Profile.roles self.share.group.profile val1.signers
                val.preparers 0#usize
            let b1 := core.option.Option.is_none o
            if b1
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              if val.outsiders != 0#u32
              then ok (core.result.Result.Err seed_engine.Abort.Order)
              else
                if self.share.group.profile.sealed
                then
                  let s1 := alloc.vec.Vec.deref self.admitted
                  let b2 ←
                    core.slice.Slice.contains core.cmp.PartialEqU32 s1
                      val1.signers
                  if b2
                  then
                    let (items1, kits1, «open») ← party.Party.held self
                    let i ← items1 + kits1
                    let i1 ← i + «open»
                    let i2 ←
                      party.room val1.task
                        self.share.group.profile.cores.stages
                    let i3 ← i1 + i2
                    if i3 > party.MOST_HELD
                    then ok (core.result.Result.Err seed_engine.Abort.Order)
                    else
                      let r3 ← party.Party.places self val1
                      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                      match cf3 with
                      | core.ops.control_flow.ControlFlow.Continue val2 =>
                        ok (core.result.Result.Ok (val, val1, val2))
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (seed_engine.name.Request × order.Order ×
                          (alloc.vec.Vec Std.Usize)) (core.convert.FromSame
                          seed_engine.Abort) residual
                  else
                    let i ← rule.NAMED
                    let b3 ← view.Limits.holds self.limits i
                    if b3
                    then ok (core.result.Result.Err seed_engine.Abort.Order)
                    else
                      let (items1, kits1, «open») ← party.Party.held self
                      let i1 ← items1 + kits1
                      let i2 ← i1 + «open»
                      let i3 ←
                        party.room val1.task
                          self.share.group.profile.cores.stages
                      let i4 ← i2 + i3
                      if i4 > party.MOST_HELD
                      then ok (core.result.Result.Err seed_engine.Abort.Order)
                      else
                        let r3 ← party.Party.places self val1
                        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                        match cf3 with
                        | core.ops.control_flow.ControlFlow.Continue val2 =>
                          ok (core.result.Result.Ok (val, val1, val2))
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (seed_engine.name.Request × order.Order ×
                            (alloc.vec.Vec Std.Usize)) (core.convert.FromSame
                            seed_engine.Abort) residual
                else
                  let (items1, kits1, «open») ← party.Party.held self
                  let i ← items1 + kits1
                  let i1 ← i + «open»
                  let i2 ←
                    party.room val1.task self.share.group.profile.cores.stages
                  let i3 ← i1 + i2
                  if i3 > party.MOST_HELD
                  then ok (core.result.Result.Err seed_engine.Abort.Order)
                  else
                    let r3 ← party.Party.places self val1
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      ok (core.result.Result.Ok (val, val1, val2))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (seed_engine.name.Request × order.Order ×
                        (alloc.vec.Vec Std.Usize)) (core.convert.FromSame
                        seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (seed_engine.name.Request × order.Order × (alloc.vec.Vec
              Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (seed_engine.name.Request × order.Order × (alloc.vec.Vec
            Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (seed_engine.name.Request × order.Order × (alloc.vec.Vec Std.Usize))
          (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::party::{serac::party::Party}::begin]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.begin
  (self : party.Party) (salt : seed_engine.name.Salt)
  (request : seed_engine.name.Request) (order1 : order.Order)
  (places : Slice Std.Usize) (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (party.Running × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  match order1.task with
  | order.Task.Attempts turn names =>
    let s := alloc.vec.Vec.deref names
    let s1 := alloc.vec.Vec.deref self.pool.items
    let r ←
      attempts.Batch.start self.share self.keys self.noise self.limits salt
        request order1.signers turn s s1 places fresh
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, out) := val
      ok (core.result.Result.Ok (party.Running.Attempts b, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Running × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | order.Task.Nonces count _ =>
    let r ←
      nonces.Batch.start self.share self.keys salt request self.limits
        order1.signers count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, out) := val
      ok (core.result.Result.Ok (party.Running.Nonces b, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Running × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | order.Task.Kits count =>
    let r ←
      kits.Batch.start self.share self.keys salt request order1.signers count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (b, out) := val
      ok (core.result.Result.Ok (party.Running.Kits b, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Running × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual

/-- [serac::party::{serac::party::Party}::join]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.join
  (self : party.Party) (fresh : Array Std.U8 48#usize) (request : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let r ← party.Party.admit self request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (request1, order1, places) := val
    let (o, o1) := core.option.Option.take self.salt
    match o with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with salt := o1 })
    | some salt =>
      let s := alloc.vec.Vec.deref places
      let r1 ←
        party.Party.begin { self with salt := o1 } salt request1 order1 s fresh
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (running, out) := val1
        let (p, t) ←
          match order1.task with
          | order.Task.Attempts _ names =>
            do
            let i := alloc.vec.Vec.len names
            let i1 ← lift (UScalar.cast .U64 i)
            let (i2, i3) := self.used
            let i4 ← i2 + i1
            ok ((i4, i3), order1.task)
          | order.Task.Nonces _ _ => ok (self.used, order1.task)
          | order.Task.Kits _ => ok (self.used, order1.task)
        let i ← lift (core.num.U64.saturating_add self.batches 1#u64)
        let s1 := alloc.vec.Vec.deref places
        let p1 ← pool.Pool.lock self.pool self.limits s1
        ok (core.result.Result.Ok out,
          {
            self
              with
              salt := o1,
              work := (some (running, { order1 with task := t })),
              pool := p1,
              used := p,
              batches := i
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, { self with salt := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [serac::party::{serac::party::Party}::waits_for_verdict]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.waits_for_verdict (self : party.Party) : Result Bool := do
  match self.work with
  | none => ok false
  | some p =>
    let (r, _) := p
    match r with
    | party.Running.Attempts b => attempts.Batch.waits_for_verdict b
    | party.Running.Nonces b => nonces.Batch.waits_for_verdict b
    | party.Running.Kits b => kits.Batch.waits_for_verdict b

/-- [serac::party::{serac::party::Party}::abandon]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.abandon (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.fail self.pool self.limits
  ok { self with work := none, pool := p }

/-- [serac::party::{serac::party::Party}::step]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.step
  (self : party.Party) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some p =>
    let (r, o) := p
    match r with
    | party.Running.Attempts b =>
      let (out, b1) ← attempts.Batch.step b self.share self.keys reply
      let b2 ← core.result.Result.is_err out
      if b2
      then
        let self1 ←
          party.Party.abandon
            { self with work := (some (party.Running.Attempts b1, o)) }
        ok (out, self1)
      else
        ok (out, { self with work := (some (party.Running.Attempts b1, o)) })
    | party.Running.Nonces b =>
      let (out, b1) ← nonces.Batch.step b self.share self.keys reply
      let b2 ← core.result.Result.is_err out
      if b2
      then
        let self1 ←
          party.Party.abandon
            { self with work := (some (party.Running.Nonces b1, o)) }
        ok (out, self1)
      else ok (out, { self with work := (some (party.Running.Nonces b1, o)) })
    | party.Running.Kits b =>
      let (out, b1) ← kits.Batch.step b self.share self.keys reply
      let b2 ← core.result.Result.is_err out
      if b2
      then
        let self1 ←
          party.Party.abandon
            { self with work := (some (party.Running.Kits b1, o)) }
        ok (out, self1)
      else ok (out, { self with work := (some (party.Running.Kits b1, o)) })

/-- [serac::party::{serac::party::Party}::hold_kits]: loop body 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop_body]
def _root_.serac.party.Party.hold_kits_loop.body
  (batch : Array Std.U8 64#usize) (made : alloc.vec.Vec items.Kit)
  (p : pool.Pool) :
  Result (ControlFlow ((alloc.vec.Vec items.Kit) × pool.Pool) (pool.Pool ×
    (alloc.vec.Vec items.Kit)))
  := do
  let (o, made1) ← alloc.vec.Vec.pop Global made
  match o with
  | none => ok (done (p, made1))
  | some kit =>
    let i := alloc.vec.Vec.len made1
    let v ←
      alloc.vec.Vec.push p.kits (({ batch, index := i } : order.Name), kit)
    ok (cont (made1, { p with kits := v }))

/-- [serac::party::{serac::party::Party}::hold_kits]: loop 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop]
def _root_.serac.party.Party.hold_kits_loop
  (made : alloc.vec.Vec items.Kit) (p : pool.Pool)
  (batch : Array Std.U8 64#usize) :
  Result (pool.Pool × (alloc.vec.Vec items.Kit))
  := do
  loop
    (fun (made1, p1) => party.Party.hold_kits_loop.body batch made1 p1)
    (made, p)

/-- [serac::party::{serac::party::Party}::hold_kits]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.hold_kits
  (self : party.Party) (batch : Array Std.U8 64#usize) (signers : Std.U32)
  (made : alloc.vec.Vec items.Kit) (blinds : items.Blinds) :
  Result ((alloc.vec.Vec Std.U8) × party.Party)
  := do
  let first ←
    profile.Kind.Insts.CoreCmpPartialEqKind.eq self.share.group.profile.kind
      profile.Kind.First
  let i ← signers >>> self.share.me
  let i1 ← lift (i &&& 1#u32)
  if i1 = 1#u32
  then
    let (p, made1) ← party.Party.hold_kits_loop made self.pool batch
    let made2 ← alloc.vec.Vec.clear Global made1
    let (s, _) ← alloc.vec.Vec.spare_capacity_mut Global made2
    let _ ← SliceMaybeUninit.Insts.ZeroizeZeroize.zeroize s
    if first
    then
      let v ← alloc.vec.Vec.push p.pools (batch, signers, blinds)
      ok (alloc.vec.Vec.new Std.U8,
        { self with pool := { p with pools := v } })
    else ok (alloc.vec.Vec.new Std.U8, { self with pool := p })
  else
    let out ←
      if first
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
        let s := alloc.vec.Vec.deref v
        let s1 := alloc.vec.Vec.deref made
        deposits.of_pool (self.share, self.limits) s batch blinds s1
      else ok (alloc.vec.Vec.new Std.U8)
    let made1 ← alloc.vec.Vec.clear Global made
    let (s, _) ← alloc.vec.Vec.spare_capacity_mut Global made1
    let _ ← SliceMaybeUninit.Insts.ZeroizeZeroize.zeroize s
    if first
    then
      let v ← alloc.vec.Vec.push self.pool.pools (batch, signers, blinds)
      ok (out, { self with pool := { self.pool with pools := v } })
    else ok (out, self)

/-- [serac::party::{serac::party::Party}::hold_nonces]: loop body 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop_body]
def _root_.serac.party.Party.hold_nonces_loop.body
  (batch : Array Std.U8 64#usize) (pool1 : Option (Array Std.U8 64#usize))
  (made : alloc.vec.Vec items.Nonce) (p : pool.Pool) :
  Result (ControlFlow ((alloc.vec.Vec items.Nonce) × pool.Pool) pool.Pool)
  := do
  let (o, made1) ← alloc.vec.Vec.pop Global made
  match o with
  | none => ok (done p)
  | some y =>
    let i := alloc.vec.Vec.len made1
    let v ←
      alloc.vec.Vec.push p.items
        ({
           «name» := { batch, index := i },
           item := (pool.Item.Nonce y pool1),
           state := pool.State.Free
         } : pool.Held)
    ok (cont (made1, { p with items := v }))

/-- [serac::party::{serac::party::Party}::hold_nonces]: loop 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop]
def _root_.serac.party.Party.hold_nonces_loop
  (made : alloc.vec.Vec items.Nonce) (p : pool.Pool)
  (batch : Array Std.U8 64#usize) (pool1 : Option (Array Std.U8 64#usize)) :
  Result pool.Pool
  := do
  loop
    (fun (made1, p1) => party.Party.hold_nonces_loop.body batch pool1 made1 p1)
    (made, p)

/-- [serac::party::{serac::party::Party}::hold_nonces]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.hold_nonces
  (self : party.Party) (batch : Array Std.U8 64#usize) (signers : Std.U32)
  (pool1 : Option (Array Std.U8 64#usize)) (made : alloc.vec.Vec items.Nonce) :
  Result ((alloc.vec.Vec Std.U8) × party.Party)
  := do
  let i ← signers >>> self.share.me
  let i1 ← lift (i &&& 1#u32)
  if i1 = 1#u32
  then
    let p ← party.Party.hold_nonces_loop made self.pool batch pool1
    ok (alloc.vec.Vec.new Std.U8, { self with pool := p })
  else
    match pool1 with
    | none => ok (alloc.vec.Vec.new Std.U8, self)
    | some pool2 =>
      let o ← pool.Pool.pool self.pool pool2
      match o with
      | none => ok (alloc.vec.Vec.new Std.U8, self)
      | some «at» =>
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
        let s := alloc.vec.Vec.deref v
        let (_, _, b) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × Std.U32 × items.Blinds)) self.pool.pools «at»
        let s1 := alloc.vec.Vec.deref made
        let v1 ←
          deposits.of_nonces (self.share, self.limits) s pool2 b batch s1
        ok (v1, self)

/-- [serac::party::{serac::party::Party}::unknown]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.unknown
  (self : party.Party) (batch : Array Std.U8 64#usize) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let b ← pool.Pool.knows self.pool batch
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Used)
  else ok (core.result.Result.Ok ())

/-- [serac::party::{serac::party::Party}::end]: loop body 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop_body]
def _root_.serac.party.Party.end_loop.body
  (l : view.Limits) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec attempts.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    attempts.Attempt)) (alloc.vec.Vec attempts.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let i ← rule.TRUE_VOIDS
    let b ← view.Limits.holds l i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        attempts.Attempt) v k
    let v1 := index_mut_back { a with void := (a.void || (¬ b)) }
    ok (cont (iter1, v1))

/-- [serac::party::{serac::party::Party}::end]: loop 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop]
def _root_.serac.party.Party.end_loop
  (iter : core.ops.range.Range Std.Usize) (l : view.Limits)
  (v : alloc.vec.Vec attempts.Attempt) :
  Result (alloc.vec.Vec attempts.Attempt)
  := do
  loop
    (fun (iter1, v1) => party.Party.end_loop.body l iter1 v1)
    (iter, v)

/-- [serac::party::{serac::party::Party}::end]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.end
  (self : party.Party) (running : party.Running) (order1 : order.Order)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  match running with
  | party.Running.Attempts b =>
    match order1.task with
    | order.Task.Attempts _ names =>
      let r ← attempts.Batch.finish b self.share reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← party.Party.unknown self val.digest
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i := alloc.vec.Vec.len val.attempts
          let v ←
            party.Party.end_loop { start := 0#usize, «end» := i } self.limits
              val.attempts
          let s := alloc.vec.Vec.deref names
          let p ←
            pool.Pool.pass self.pool self.limits s order1.signers
              { val with attempts := v }
          ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
            { self with pool := p })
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
    | order.Task.Nonces _ _ =>
      ok (core.result.Result.Err seed_engine.Abort.Order, self)
    | order.Task.Kits _ =>
      ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | party.Running.Nonces b =>
    match order1.task with
    | order.Task.Attempts _ _ =>
      ok (core.result.Result.Err seed_engine.Abort.Order, self)
    | order.Task.Nonces _ pool1 =>
      let r ← nonces.Batch.finish b self.share reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (digest, made) := val
        let r1 ← party.Party.unknown self digest
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (v, self1) ←
            party.Party.hold_nonces self digest order1.signers pool1 made
          ok (core.result.Result.Ok v, self1)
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
    | order.Task.Kits _ =>
      ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | party.Running.Kits b =>
    let r ← kits.Batch.finish b self.share reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (digest, made, blinds) := val
      let r1 ← party.Party.unknown self digest
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (v, self1) ←
          party.Party.hold_kits self digest order1.signers made blinds
        ok (core.result.Result.Ok v, self1)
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

/-- [serac::party::{serac::party::Party}::verdict]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.verdict
  (self : party.Party) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some p =>
    let (running, order1) := p
    let (out, self1) ←
      party.Party.end { self with work := o1 } running order1 reply
    let b ← core.result.Result.is_err out
    if b
    then
      let p1 ← pool.Pool.fail self1.pool self1.limits
      ok (out, { self1 with pool := p1 })
    else ok (out, self1)

/-- [serac::party::{serac::party::Party}::withdraw]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.withdraw (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.close_flights self.pool
  ok { self with pool := p }

/-- [serac::party::{serac::party::Party}::discard]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.discard (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.Insts.CoreDefaultDefault.default
  ok { self with work := none, pool := p }

/-- [serac::party::{serac::party::Party}::released]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.released
  (self : party.Party) («at» : Std.Usize) (f : pool.Flight)
  (spent : Option pool.Held) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec Std.U8))
  := do
  match f.kit with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, out)
  | some t =>
    let («name», kit, t1) := t
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.layer
    let layer ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice (Array
        Std.U8 32#usize)) v ()
    let «open» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
        self.pool.attempts «at»
    let b ←
      profile.Kind.Insts.CoreCmpPartialEqKind.eq self.share.group.profile.kind
        profile.Kind.Second
    if b
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
          f.rest ()
      release.send { signers := «open».signers, d := f.d } self.share 
        self.keys layer self.limits f.view «open».data (s, f.point, kit) out
    else
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice order.Name)
          «open».names 0#usize
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice order.Name)
          «open».names 0#usize
      match spent with
      | none =>
        let z ←
          sign.Step.response { signers := «open».signers, d := f.d } 
            self.share f.view «open».data
        let s := alloc.vec.Vec.deref f.opened
        let s1 := alloc.vec.Vec.deref z
        let (result, out1) ←
          answer.send_answer (self.share, layer, self.limits)
            { kit := («name».batch, «name».index), nonce := (n.batch, n1.index)
            } kit f.d s s1 out
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) z
        ok (result, out1)
      | some h =>
        match h.item with
        | pool.Item.Block _ =>
          let z ←
            sign.Step.response { signers := «open».signers, d := f.d }
              self.share f.view «open».data
          let s := alloc.vec.Vec.deref f.opened
          let s1 := alloc.vec.Vec.deref z
          let (result, out1) ←
            answer.send_answer (self.share, layer, self.limits)
              {
                kit := («name».batch, «name».index),
                nonce := (n.batch, n1.index)
              } kit f.d s s1 out
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) z
          ok (result, out1)
        | pool.Item.Nonce nonce _ =>
          let o ← pool.Pool.pool self.pool «name».batch
          match o with
          | none => ok (core.result.Result.Err seed_engine.Abort.Used, out)
          | some pool1 =>
            let (_, _, blinds) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                ((Array Std.U8 64#usize) × Std.U32 × items.Blinds))
                self.pool.pools pool1
            let s := alloc.vec.Vec.deref nonce.u
            let out1 ←
              answer.send_open (self.share, layer, self.limits)
                {
                  kit := («name».batch, «name».index),
                  nonce := (n.batch, n1.index)
                } kit f.d t1 f.view.d blinds s out
            ok (core.result.Result.Ok (), out1)

/-- [serac::party::{serac::party::Party}::erase]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.erase
  (self : party.Party) (held : pool.Held) : Result party.Party := do
  let i ← rule.SPEND
  let b ← view.Limits.holds self.limits i
  if b
  then ok self
  else
    let v ← alloc.vec.Vec.push self.pool.items held
    ok { self with pool := { self.pool with items := v } }

/-- [serac::party::{serac::party::Party}::spend]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.spend
  (self : party.Party) («at» : Std.Usize) (part : Std.Usize) :
  Result ((core.result.Result pool.Held seed_engine.Abort) × party.Party)
  := do
  let r ← pool.Pool.bound self.pool «at» part
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (h, v) ← alloc.vec.Vec.swap_remove Global self.pool.items val
    ok (core.result.Result.Ok h,
      { self with pool := { self.pool with items := v } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Held (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [serac::party::{serac::party::Party}::release]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.release
  (self : party.Party) («at» : Std.Usize) (f : pool.Flight)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let b := core.option.Option.is_none f.kit
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
  else
    let i ← self.share.group.profile.cores.stages + 1#usize
    if f.sent != i
    then
      let (r, out1) ← party.Party.released self «at» f none out
      ok (r, self, out1)
    else
      let (r, self1) ← party.Party.spend self «at» 0#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (i1, i2) := self1.used
        let i3 ← i2 + 1#u64
        let (r1, out1) ←
          party.Party.released { self1 with used := (i1, i3) } «at» f (some
            val) out
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let self2 ← party.Party.erase { self1 with used := (i1, i3) } val
          ok (core.result.Result.Ok (), self2, out1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame seed_engine.Abort) residual
          ok (r2, { self1 with used := (i1, i3) }, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self1, out)

/-- [serac::party::{serac::party::Party}::serves]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.serves
  (self : party.Party) (i : Std.Usize) (signers : Std.U32)
  (pool1 : Option (Array Std.U8 64#usize)) :
  Result Bool
  := do
  let (_, k) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (order.Name ×
      items.Kit)) self.pool.kits i
  let sets : Bool ←
    if k.signers = signers
    then ok true
    else
      do
      let i1 ← rule.SETS
      let b ← view.Limits.holds self.limits i1
      ok (¬ b)
  let named : Bool ←
    match pool1 with
    | none => ok true
    | some pool2 =>
      do
      let (n, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (order.Name
          × items.Kit)) self.pool.kits i
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 pool2 n.batch
  if sets
  then
    if named
    then ok true
    else let i1 ← rule.POOL
         let b ← view.Limits.holds self.limits i1
         ok (¬ b)
  else ok false

/-- [serac::party::{serac::party::Party}::point]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.point
  (self : party.Party) («at» : Std.Usize) (i : Std.Usize)
  (t : answer.Statistic) :
  Result (core.result.Result Std.U64 seed_engine.Abort)
  := do
  let r ← pool.Pool.bound self.pool «at» 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        self.pool.items val
    match h.item with
    | pool.Item.Block _ => ok (core.result.Result.Err seed_engine.Abort.Used)
    | pool.Item.Nonce nonce pool1 =>
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
          self.pool.attempts «at»
      let b ← party.Party.serves self i o.signers pool1
      if b
      then
        let s := alloc.vec.Vec.deref nonce.u
        let s1 := alloc.vec.Vec.deref self.share.gamma
        let i1 ← answer.Statistic.on t s s1
        let (_, k) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (order.Name × items.Kit)) self.pool.kits i
        let i2 ← seed_engine.prime.add i1 k.mask
        ok (core.result.Result.Ok i2)
      else ok (core.result.Result.Err seed_engine.Abort.Used)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U64 (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::party::{serac::party::Party}::take_kit]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.take_kit
  (self : party.Party) («at» : Std.Usize) (f : pool.Flight)
  (bytes : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    pool.Flight)
  := do
  let i := Slice.len bytes
  if i < 10#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, f)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 8#usize }
    let i1 ← Slice.index_usize bytes 8#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← Slice.index_usize bytes 9#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← 256#usize * i4
    let i6 ← i2 + i5
    let o ← pool.Pool.kit self.pool s i6
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, f)
    | some i7 =>
      let t ← answer.Statistic.new self.limits f.view.c
      let r ← party.Party.point self «at» i7 t
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let ((«name», kit), v) ←
          alloc.vec.Vec.swap_remove Global self.pool.kits i7
        let a ← sign.named self.limits f.d «name»
        ok (core.result.Result.Ok (),
          { self with pool := { self.pool with kits := v } },
          { f with d := a, kit := (some («name», kit, t)), point := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self, f)

/-- [serac::party::{serac::party::Party}::next]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.next
  (self : party.Party) («at» : Std.Usize) (f : pool.Flight)
  (bytes : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party ×
    pool.Flight × (alloc.vec.Vec Std.U8))
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.pool.attempts «at»
  let i ← f.sent + 1#usize
  if i > self.share.group.profile.cores.stages
  then
    let (r, self1, out1) ←
      party.Party.release self «at» { f with sent := i, waits := true } out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok 0#usize, self1,
        { f with sent := i, waits := true }, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self1, { f with sent := i, waits := true }, out1)
  else
    if i = self.share.group.profile.cores.stages
    then
      let (r, self1, f1) ←
        party.Party.take_kit self «at» { f with sent := i, waits := true }
          bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r1, self2) ← party.Party.spend self1 «at» f1.sent
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let n ←
            nunatak_cores.profile.Profile.block self.share.group.profile.cores
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
              32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))) self2.layer
          let layer ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              (Array Std.U8 32#usize)) v ()
          match val.item with
          | pool.Item.Block block =>
            let s := alloc.vec.Vec.deref f1.view.parts
            let («from», out1) ←
              sealed.Limits.room self2.limits s f1.sent self2.share.me out
            let i1 ← f1.sent - 1#usize
            let i2 ← i1 * n
            let i3 ← f1.sent * n
            let (s1, index_mut_back) ←
              alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) 
                f1.rest { start := i2, «end» := i3 }
            let (s2, out2) ←
              sign.Step.stage { signers := o.signers, d := f1.d } self2.share
                layer self2.limits f1.view block s1 out1
            let out3 ←
              sign.Step.mask { signers := o.signers, d := f1.d } self2.share
                layer self2.limits f1.point out2
            let out4 ←
              sealed.Step.seal { signers := o.signers, d := f1.d } self2.share
                layer self2.limits f1.sent (out3, «from»)
            let b ←
              profile.Kind.Insts.CoreCmpPartialEqKind.eq
                self.share.group.profile.kind profile.Kind.First
            let (p, v1, p1, out5) ←
              if b
              then
                do
                let o1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    pool.Open) self2.pool.attempts «at»
                let (p2, out6) ←
                  sign.Step.tags { signers := o.signers, d := f1.d }
                    self2.share layer self2.limits f1.view o1.data out4
                let v2 := index_mut_back s2
                ok (self2.pool, v2, p2, out6)
              else
                let v2 := index_mut_back s2
                ok (self2.pool, v2, f1.own, out4)
            let self3 ← party.Party.erase { self2 with pool := p } val
            let i4 ← lift (UScalar.cast_fromBool .Usize true)
            let i5 ← 10#usize * i4
            ok (core.result.Result.Ok i5, self3,
              { f1 with rest := v1, own := p1 }, out5)
          | pool.Item.Nonce _ _ =>
            ok (core.result.Result.Err seed_engine.Abort.Used, self2, f1, out)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Std.Usize (core.convert.FromSame seed_engine.Abort) residual
          ok (r2, self2, f1, out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self1, f1, out)
    else
      let (r, self1) ← party.Party.spend self «at» i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let n ←
          nunatak_cores.profile.Profile.block self.share.group.profile.cores
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self1.layer
        let layer ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice (Array
            Std.U8 32#usize)) v ()
        match val.item with
        | pool.Item.Block block =>
          let s := alloc.vec.Vec.deref f.view.parts
          let («from», out1) ←
            sealed.Limits.room self1.limits s i self1.share.me out
          let i1 ← i - 1#usize
          let i2 ← i1 * n
          let i3 ← i * n
          let (s1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U32) f.rest { start := i2, «end» := i3 }
          let (s2, out2) ←
            sign.Step.stage { signers := o.signers, d := f.d } self1.share
              layer self1.limits f.view block s1 out1
          let out3 ←
            sealed.Step.seal { signers := o.signers, d := f.d } self1.share
              layer self1.limits i (out2, «from»)
          let self2 ← party.Party.erase self1 val
          let i4 ← lift (UScalar.cast_fromBool .Usize false)
          let i5 ← 10#usize * i4
          let v1 := index_mut_back s2
          ok (core.result.Result.Ok i5, self2,
            { f with sent := i, waits := true, rest := v1 }, out3)
        | pool.Item.Nonce _ _ =>
          ok (core.result.Result.Err seed_engine.Abort.Used, self1,
            { f with sent := i, waits := true }, out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self1, { f with sent := i, waits := true }, out)

/-- [serac::party::{serac::party::Party}::reply]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.reply
  (self : party.Party) («at» : Std.Usize) (bytes : Slice Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party)
  := do
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.pool.attempts «at»
  match o.flight with
  | none =>
    let v := index_mut_back o
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with pool := { self.pool with attempts := v } })
  | some f =>
    if f.sent > self.share.group.profile.cores.stages
    then
      let i := Slice.len bytes
      let i1 ← answer.OPEN
      if i < i1
      then
        let v := index_mut_back o
        ok (core.result.Result.Err seed_engine.Abort.Malformed,
          { self with pool := { self.pool with attempts := v } })
      else
        let b ← deposits.Both.zeros (1#usize, 1#usize)
        let i2 ← answer.OPEN
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
            { «end» := i2 }
        let (r, _) ← deposits.Both.add b s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i3 ← answer.OPEN
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
              { «end» := i3 }
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          let i4 ← answer.OPEN
          let v1 :=
            index_mut_back
              { o with flight := (some { f with waits := false, opened := v })
              }
          ok (core.result.Result.Ok i4,
            { self with pool := { self.pool with attempts := v1 } })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Std.Usize (core.convert.FromSame seed_engine.Abort) residual
          let v := index_mut_back o
          ok (r1, { self with pool := { self.pool with attempts := v } })
    else
      let b ←
        profile.Kind.Insts.CoreCmpPartialEqKind.eq
          self.share.group.profile.kind profile.Kind.First
      let tags : Bool ←
        if b
        then ok (f.sent = self.share.group.profile.cores.stages)
        else ok false
      let s := alloc.vec.Vec.deref f.view.parts
      let common ← view.Limits.reply_bytes self.limits s f.sent
      let i := Slice.len bytes
      let i1 ← lift (UScalar.cast_fromBool .Usize tags)
      let i2 ← 64#usize * i1
      let i3 ← common + i2
      if i < i3
      then
        let v := index_mut_back o
        ok (core.result.Result.Err seed_engine.Abort.Malformed,
          { self with pool := { self.pool with attempts := v } })
      else
        if tags
        then
          let i4 ← common + 32#usize
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
              { start := common, «end» := i4 }
          let r ← seed_engine.wire.take_f s1
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i5 ← common + 32#usize
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
                { start := i5 }
            let k ← seed_engine.k.K.decode s2
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
                { «end» := common }
            let (r1, v) ← view.View.take f.view self.limits f.sent s3
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let i6 ← rule.TAGS
              let b1 ← view.Limits.holds self.limits i6
              if b1
              then
                let b2 ← sign.check self.share v f.own (val, k)
                if b2
                then
                  let s4 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                      bytes { «end» := common }
                  let a ← sign.next self.limits f.d s4
                  let p ←
                    if val1
                    then
                      let v1 :=
                        index_mut_back
                          {
                            o
                              with
                              flight :=
                                (some
                                  { f with view := v, d := a, waits := false })
                          }
                      ok { self.pool with attempts := v1 }
                    else
                      do
                      let i7 ← rule.CLOSE
                      let b3 ← view.Limits.holds self.limits i7
                      if b3
                      then
                        let v1 :=
                          index_mut_back
                            {
                              o
                                with
                                flight :=
                                  (some
                                    { f with view := v, d := a, waits := false
                                    })
                            }
                        pool.Pool.close { self.pool with attempts := v1 } «at»
                      else
                        let v1 :=
                          index_mut_back
                            {
                              o
                                with
                                flight :=
                                  (some
                                    { f with view := v, d := a, waits := false
                                    })
                            }
                        ok { self.pool with attempts := v1 }
                  let i7 ← lift (UScalar.cast_fromBool .Usize true)
                  let i8 ← 64#usize * i7
                  let i9 ← common + i8
                  ok (core.result.Result.Ok i9, { self with pool := p })
                else
                  let v1 :=
                    index_mut_back
                      { o with flight := (some { f with view := v }) }
                  let self1 ←
                    party.Party.discard
                      { self with pool := { self.pool with attempts := v1 } }
                  ok (core.result.Result.Err seed_engine.Abort.Test, self1)
              else
                let s4 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
                    { «end» := common }
                let a ← sign.next self.limits f.d s4
                let p ←
                  if val1
                  then
                    let v1 :=
                      index_mut_back
                        {
                          o
                            with
                            flight :=
                              (some
                                { f with view := v, d := a, waits := false })
                        }
                    ok { self.pool with attempts := v1 }
                  else
                    do
                    let i7 ← rule.CLOSE
                    let b2 ← view.Limits.holds self.limits i7
                    if b2
                    then
                      let v1 :=
                        index_mut_back
                          {
                            o
                              with
                              flight :=
                                (some
                                  { f with view := v, d := a, waits := false })
                          }
                      pool.Pool.close { self.pool with attempts := v1 } «at»
                    else
                      let v1 :=
                        index_mut_back
                          {
                            o
                              with
                              flight :=
                                (some
                                  { f with view := v, d := a, waits := false })
                          }
                      ok { self.pool with attempts := v1 }
                let i7 ← lift (UScalar.cast_fromBool .Usize true)
                let i8 ← 64#usize * i7
                let i9 ← common + i8
                ok (core.result.Result.Ok i9, { self with pool := p })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Std.Usize (core.convert.FromSame seed_engine.Abort) residual
              let v1 :=
                index_mut_back { o with flight := (some { f with view := v }) }
              ok (r2, { self with pool := { self.pool with attempts := v1 } })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Std.Usize (core.convert.FromSame seed_engine.Abort) residual
            let v := index_mut_back o
            ok (r1, { self with pool := { self.pool with attempts := v } })
        else
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
              { «end» := common }
          let (r, v) ← view.View.take f.view self.limits f.sent s1
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
                { «end» := common }
            let a ← sign.next self.limits f.d s2
            let p ←
              if val
              then
                let v1 :=
                  index_mut_back
                    {
                      o
                        with
                        flight :=
                          (some { f with view := v, d := a, waits := false })
                    }
                ok { self.pool with attempts := v1 }
              else
                do
                let i4 ← rule.CLOSE
                let b1 ← view.Limits.holds self.limits i4
                if b1
                then
                  let v1 :=
                    index_mut_back
                      {
                        o
                          with
                          flight :=
                            (some { f with view := v, d := a, waits := false })
                      }
                  pool.Pool.close { self.pool with attempts := v1 } «at»
                else
                  let v1 :=
                    index_mut_back
                      {
                        o
                          with
                          flight :=
                            (some { f with view := v, d := a, waits := false })
                      }
                  ok { self.pool with attempts := v1 }
            let i4 ← lift (UScalar.cast_fromBool .Usize false)
            let i5 ← 64#usize * i4
            let i6 ← common + i5
            ok (core.result.Result.Ok i6, { self with pool := p })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Std.Usize (core.convert.FromSame seed_engine.Abort) residual
            let v1 :=
              index_mut_back { o with flight := (some { f with view := v }) }
            ok (r1, { self with pool := { self.pool with attempts := v1 } })

/-- [serac::party::{serac::party::Party}::start]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.start
  (self : party.Party) (approval : party.Approval) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let «open» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.pool.attempts «at»
  let b := core.option.Option.is_some «open».flight
  if b
  then
    let i ← rule.ONCE
    let b1 ← view.Limits.holds self.limits i
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
    else
      let d ← sign.first self.limits «open».batch «open».k approval.message
      let s := alloc.vec.Vec.deref «open».data.difference
      let view1 ← view.View.new self.limits s approval.mu «open».signers
      let s1 := alloc.vec.Vec.deref view1.parts
      let («from», out1) ←
        sealed.Limits.room self.limits s1 0#usize self.share.me out
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.layer
      let s2 := alloc.vec.Vec.deref v
      let out2 ←
        sign.Step.top { signers := «open».signers, d } self.share s2
          self.limits view1 «open».data out1
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.layer
      let s3 := alloc.vec.Vec.deref v1
      let out3 ←
        sealed.Step.seal { signers := «open».signers, d } self.share s3
          self.limits 0#usize (out2, «from»)
      let rest ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.CORE
      let (o, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pool.Open) self.pool.attempts «at»
      let v2 :=
        index_mut_back
          {
            o
              with
              flight :=
                (some
                  {
                    message := approval.message,
                    view := view1,
                    d,
                    sent := 0#usize,
                    waits := true,
                    rest,
                    kit := none,
                    point := 0#u64,
                    own := (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO),
                    opened := (alloc.vec.Vec.new Std.U8)
                  })
          }
      ok (core.result.Result.Ok (),
        { self with pool := { self.pool with attempts := v2 } }, out3)
  else
    let d ← sign.first self.limits «open».batch «open».k approval.message
    let s := alloc.vec.Vec.deref «open».data.difference
    let view1 ← view.View.new self.limits s approval.mu «open».signers
    let s1 := alloc.vec.Vec.deref view1.parts
    let («from», out1) ←
      sealed.Limits.room self.limits s1 0#usize self.share.me out
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.layer
    let s2 := alloc.vec.Vec.deref v
    let out2 ←
      sign.Step.top { signers := «open».signers, d } self.share s2 self.limits
        view1 «open».data out1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.layer
    let s3 := alloc.vec.Vec.deref v1
    let out3 ←
      sealed.Step.seal { signers := «open».signers, d } self.share s3
        self.limits 0#usize (out2, «from»)
    let rest ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.CORE
    let (o, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice pool.Open)
        self.pool.attempts «at»
    let v2 :=
      index_mut_back
        {
          o
            with
            flight :=
              (some
                {
                  message := approval.message,
                  view := view1,
                  d,
                  sent := 0#usize,
                  waits := true,
                  rest,
                  kit := none,
                  point := 0#u64,
                  own := (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO),
                  opened := (alloc.vec.Vec.new Std.U8)
                })
        }
    ok (core.result.Result.Ok (),
      { self with pool := { self.pool with attempts := v2 } }, out3)

/-- [serac::party::{serac::party::Party}::in_turn]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.in_turn
  (self : party.Party) (approval : party.Approval) («at» : Std.Usize)
  (reply : Bool) :
  Result Bool
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.pool.attempts «at»
  match o.flight with
  | none => ok false
  | some f =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 f.message
        approval.message
    if b
    then
      if f.waits = reply
      then ok true
      else let i ← rule.ONCE
           let b1 ← view.Limits.holds self.limits i
           ok (¬ b1)
    else ok false

/-- [serac::party::{serac::party::Party}::entry]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.entry
  (self : party.Party) (approval : party.Approval) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len bytes
  if i < party.ENTRY
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let i1 ← Slice.index_usize bytes 0#usize
    if i1 > party.CLOSE
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 1#usize, «end» := 9#usize }
      let i2 ← Slice.index_usize bytes 9#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let o ← pool.Pool.attempt self.pool s i3
      match o with
      | none =>
        let i4 ← Slice.index_usize bytes 0#usize
        if i4 = party.CLOSE
        then ok (core.result.Result.Ok party.ENTRY, self, out)
        else ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
      | some «at» =>
        let i4 ← Slice.index_usize bytes 0#usize
        if i4 = party.CLOSE
        then
          let p ← pool.Pool.close self.pool «at»
          ok (core.result.Result.Ok party.ENTRY, { self with pool := p }, out)
        else
          let o1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              pool.Open) self.pool.attempts «at»
          if o1.signers != approval.signers
          then ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
          else
            let i5 ← Slice.index_usize bytes 0#usize
            if i5 = party.START
            then
              let (r, self1, out1) ← party.Party.start self approval «at» out
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok party.ENTRY, self1, out1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Std.Usize (core.convert.FromSame seed_engine.Abort)
                    residual
                ok (r1, self1, out1)
            else
              let i6 ← Slice.index_usize bytes 0#usize
              let b ← party.Party.in_turn self approval «at» (i6 = party.REPLY)
              if b
              then
                let i7 ← Slice.index_usize bytes 0#usize
                if i7 = party.REPLY
                then
                  let s1 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      bytes { start := party.ENTRY }
                  let (r, self1) ← party.Party.reply self «at» s1
                  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    let i8 ← party.ENTRY + val
                    ok (core.result.Result.Ok i8, self1, out)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r1 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Std.Usize (core.convert.FromSame seed_engine.Abort)
                        residual
                    ok (r1, self1, out)
                else
                  let (o2, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice pool.Open)
                      self.pool.attempts «at»
                  let (o3, o4) := core.option.Option.take o2.flight
                  match o3 with
                  | none =>
                    let v := index_mut_back { o2 with flight := o4 }
                    ok (core.result.Result.Err seed_engine.Abort.Order,
                      { self with pool := { self.pool with attempts := v } },
                      out)
                  | some f =>
                    let v := index_mut_back { o2 with flight := o4 }
                    let s1 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                        bytes { start := party.ENTRY }
                    let (read, self1, f1, out1) ←
                      party.Party.next
                        { self with pool := { self.pool with attempts := v } }
                        «at» f s1 out
                    let i8 ← self1.share.group.profile.cores.stages + 1#usize
                    let b1 ←
                      profile.Kind.Insts.CoreCmpPartialEqKind.eq
                        self1.share.group.profile.kind profile.Kind.First
                    let i9 ← lift (UScalar.cast_fromBool .Usize b1)
                    let last ← i8 + i9
                    let b2 ← core.result.Result.is_err read
                    let (p, out2) ←
                      if b2
                      then
                        do
                        let p1 ← pool.Pool.close self1.pool «at»
                        ok (p1, out1)
                      else
                        do
                        let p1 ←
                          if f1.sent = last
                          then pool.Pool.close self1.pool «at»
                          else
                            do
                            let (o5, index_mut_back1) ←
                              alloc.vec.Vec.index_mut
                                (core.slice.index.SliceIndexUsizeSlice
                                pool.Open) self1.pool.attempts «at»
                            let v1 :=
                              index_mut_back1 { o5 with flight := (some f1) }
                            ok { self1.pool with attempts := v1 }
                        ok (p1, out1)
                    let cf ← core.result.Result.Insts.CoreOpsTry.branch read
                    match cf with
                    | core.ops.control_flow.ControlFlow.Continue val =>
                      let i10 ← party.ENTRY + val
                      ok (core.result.Result.Ok i10, { self1 with pool := p },
                        out2)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Std.Usize (core.convert.FromSame seed_engine.Abort)
                          residual
                      ok (r, { self1 with pool := p }, out2)
              else
                ok (core.result.Result.Err seed_engine.Abort.Order, self, out)

/-- [serac::party::{serac::party::Party}::sign]: loop body 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop_body]
def _root_.serac.party.Party.sign_loop.body
  (p : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))) (i : Std.U32)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (entries : Slice Std.U8) (self : party.Party) (out : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) (count : Std.Usize)
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow (party.Party × (alloc.vec.Vec Std.U8) × Std.Usize ×
    Std.Usize × (core.result.Result Unit seed_engine.Abort)) (party.Party ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit seed_engine.Abort)))
  := do
  let b ← core.result.Result.is_ok state
  if b
  then
    let i1 := Slice.len entries
    if «at» < i1
    then
      let (self1, out1, entry) ←
        if count < party.MOST_ENTRIES
        then
          do
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entries
              { start := «at» }
          let (entry1, self2, out2) ←
            party.Party.entry self
              { key := p, signers := i, message := a, mu := a1 } s out
          ok (self2, out2, entry1)
        else ok (self, out, core.result.Result.Err seed_engine.Abort.Malformed)
      match entry with
      | core.result.Result.Ok read =>
        let at1 ← «at» + read
        let count1 ← count + 1#usize
        ok (cont (self1, out1, at1, count1, state))
      | core.result.Result.Err why =>
        ok (cont (self1, out1, «at», count, core.result.Result.Err why))
    else ok (done (self, out, state))
  else ok (done (self, out, state))

/-- [serac::party::{serac::party::Party}::sign]: loop 0:
    Source: 'serac/src/party.rs' -/
@[rust_loop]
def _root_.serac.party.Party.sign_loop
  (self : party.Party)
  (p : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))) (i : Std.U32)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (entries : Slice Std.U8) (out : alloc.vec.Vec Std.U8) («at» : Std.Usize)
  (count : Std.Usize) (state : core.result.Result Unit seed_engine.Abort) :
  Result (party.Party × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (self1, out1, at1, count1, state1) => party.Party.sign_loop.body p i a
      a1 entries self1 out1 at1 count1 state1)
    (self, out, «at», count, state)

/-- [serac::party::{serac::party::Party}::sign]:
    Source: 'serac/src/party.rs' -/
def _root_.serac.party.Party.sign
  (self : party.Party) (approval : party.Approval) (entries : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.ne (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) approval.key (self.share.group.kid,
      self.share.group.tr)
  let state ←
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Ok ())
  let (self1, out, state1) ←
    party.Party.sign_loop self approval.key approval.signers approval.message
      approval.mu entries (alloc.vec.Vec.new Std.U8) 0#usize 0#usize state
  match state1 with
  | core.result.Result.Ok _ => ok (core.result.Result.Ok out, self1)
  | core.result.Result.Err why =>
    let p ← pool.Pool.close_flights self1.pool
    ok (core.result.Result.Err why, { self1 with pool := p })

end serac
