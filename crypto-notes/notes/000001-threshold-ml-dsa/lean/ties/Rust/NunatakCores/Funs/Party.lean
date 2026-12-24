-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Batch
import Rust.NunatakCores.Funs.CoreSrcArrayEquality
import Rust.NunatakCores.Funs.Items
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Pool
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.Rule
import Rust.NunatakCores.Funs.Sign
import Rust.NunatakCores.Funs.View
import Rust.NunatakCores.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::party::MOST_ENTRIES]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.MOST_ENTRIES : Std.Usize := 256#usize

/-- [nunatak_cores::party::APPROVED]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.APPROVED : Std.U8 := 4#u8

/-- [nunatak_cores::party::CLOSE]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.CLOSE : Std.U8 := 3#u8

/-- [nunatak_cores::party::NEXT]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.NEXT : Std.U8 := 2#u8

/-- [nunatak_cores::party::REPLY]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.REPLY : Std.U8 := 1#u8

/-- [nunatak_cores::party::MOST_DROPPED]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.MOST_DROPPED : Std.Usize := 4096#usize

/-- [nunatak_cores::party::MOST_HELD]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.MOST_HELD : Std.Usize := 8192#usize

/-- [nunatak_cores::party::has_room]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.has_room
  (held : Std.Usize) (attempts : Std.Usize) (stages : Std.Usize) :
  Result Bool
  := do
  let i ← 2#usize + stages
  let i1 ← attempts * i
  let i2 ← lift (core.num.Usize.saturating_add held i1)
  ok (i2 <= party.MOST_HELD)

/-- [nunatak_cores::party::START]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.START : Std.U8 := 0#u8

/-- [nunatak_cores::party::STACK]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.party.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [nunatak_cores::party::ENTRY]
    Source: 'nunatak-cores/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.party.ENTRY : Std.Usize := 10#usize

/-- [nunatak_cores::party::{nunatak_cores::party::Approval}::new]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Approval.new
  (group : key.Group) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option party.Approval)
  := do
  let o ← mldsa.hash.mu group.tr ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len ctx
    let i1 ← lift (UScalar.cast .U8 i)
    let s ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, i1 ]))
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, ctx, message ]))
    let message1 ← seed_engine.hash.digest (Rust.toStr "nunatak-cores/message") s1
    ok (some
      { kid := group.kid, tr := group.tr, message := message1, mu := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Approval residual

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::new]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.new
  (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result (core.result.Result party.Party seed_engine.Abort)
  := do
  let b ← profile.Profile.valid share.group.profile
  if b
  then
    let b1 ← key.Share.fits share keys
    if b1
    then
      let limits ← view.Limits.new share.group
      let v ← key.Group.encode share.group
      let s := alloc.vec.Vec.deref v
      let v1 ← sign.layer keys s
      let layer ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) v1
      let p ← pool.Pool.Insts.CoreDefaultDefault.default
      ok (core.result.Result.Ok
        {
          share,
          keys,
          layer,
          limits,
          salt := none,
          last := none,
          work := none,
          pool := p,
          joined := 0#u64,
          admitted := (alloc.vec.Vec.new Std.U32)
        })
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::admit_sets]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.admit_sets
  (self : party.Party) (sets : Slice Std.U32) : Result party.Party := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 sets
  ok { self with admitted := v }

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::group]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.group (self : party.Party) : Result key.Group := do
  ok self.share.group

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::held]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.held
  (self : party.Party) : Result (Std.Usize × Std.Usize) := do
  let i := alloc.vec.Vec.len self.pool.items
  let i1 := alloc.vec.Vec.len self.pool.attempts
  ok (i, i1)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::joined]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.impl.joined (self : party.Party) : Result Std.U64 := do
  ok self.joined

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::held_bytes]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.held_bytes (self : party.Party) : Result Std.Usize := do
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self.share.group.profile.form
      profile.Form.Exact
  let i ← if b
          then ok 23#usize
          else self.share.group.profile.middle + 4#usize
  pool.Pool.bytes self.pool i

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::gave]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.gave
  (self : party.Party) (salt : Array Std.U8 64#usize) : Result Bool := do
  match self.last with
  | none => ok false
  | some last =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 last salt

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::salt]: loop body 1:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.Party.impl.salt_loop0_loop0.body
  («prefix» : Slice Std.U8) (index : Slice Std.U8) (p : pool.Pool)
  («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec pool.Held) ×
    (alloc.vec.Vec pool.Open)))
  := do
  let i := alloc.vec.Vec.len p.items
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Held)
        p.items «at»
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) h.name.batch
        { «end» := 8#usize }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s «prefix»
    if b
    then
      let i1 ← Slice.index_usize index 0#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← Slice.index_usize index 1#usize
      let i4 ← lift (UScalar.cast .Usize i3)
      let i5 ← 256#usize * i4
      let i6 ← i2 + i5
      if h.name.index = i6
      then let p1 ← pool.Pool.drop_item p «at»
           ok (cont (p1, «at»))
      else let at1 ← «at» + 1#usize
           ok (cont (p, at1))
    else let at1 ← «at» + 1#usize
         ok (cont (p, at1))
  else ok (done (p.items, p.attempts))

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::salt]: loop 1:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.Party.impl.salt_loop0_loop0
  (p : pool.Pool) («prefix» : Slice Std.U8) (index : Slice Std.U8)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec pool.Held) × (alloc.vec.Vec pool.Open))
  := do
  loop
    (fun (p1, at1) => party.Party.impl.salt_loop0_loop0.body «prefix» index p1
      at1)
    (p, «at»)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::salt]: loop body 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.Party.impl.salt_loop0.body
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
    let i2 ← 10#usize * i
    let i3 ← i2 + 8#usize
    let «prefix» ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) dropped { start := i1, «end» := i3 }
    let i4 ← 10#usize * i
    let i5 ← i4 + 8#usize
    let index ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) dropped
        { start := i5 }
    let (v, v1) ← party.Party.impl.salt_loop0_loop0 p «prefix» index 0#usize
    ok (cont (iter1, { items := v, attempts := v1 }))

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::salt]: loop 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.Party.impl.salt_loop0
  (iter : core.ops.range.Range Std.Usize) (p : pool.Pool)
  (dropped : Slice Std.U8) :
  Result pool.Pool
  := do
  loop
    (fun (iter1, p1) => party.Party.impl.salt_loop0.body dropped iter1 p1)
    (iter, p)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::salt]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.impl.salt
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
          party.Party.impl.salt_loop0 { start := 0#usize, «end» := i4 }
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
                self.share.setup fresh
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

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::admit]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.admit
  (self : party.Party) (bytes : Slice Std.U8) :
  Result (core.result.Result (seed_engine.name.Request × items.Order ×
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
          let r2 ← items.Order.decode self.share.group.profile s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let roles ←
              profile.Roles.new self.share.group.profile val1.signers
                val.preparers
            let b1 := core.option.Option.is_none roles
            if b1
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              if val.outsiders != 0#u32
              then ok (core.result.Result.Err seed_engine.Abort.Order)
              else
                let b2 ← seed_engine.sealed.Keys.sealed self.keys
                if b2
                then
                  let s1 := alloc.vec.Vec.deref self.admitted
                  let b3 ←
                    core.slice.Slice.contains core.cmp.PartialEqU32 s1
                      val1.signers
                  if b3
                  then
                    let i := alloc.vec.Vec.len self.pool.items
                    let i1 := alloc.vec.Vec.len self.pool.attempts
                    let held ← lift (core.num.Usize.saturating_add i i1)
                    let i2 := alloc.vec.Vec.len val1.attempts
                    let b4 ←
                      party.has_room held i2 self.share.group.profile.stages
                    if b4
                    then
                      let r3 ←
                        pool.Pool.admits self.pool self.limits val1
                          val.preparers
                      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                      match cf3 with
                      | core.ops.control_flow.ControlFlow.Continue val2 =>
                        ok (core.result.Result.Ok (val, val1, val2))
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (seed_engine.name.Request × items.Order ×
                          (alloc.vec.Vec Std.Usize)) (core.convert.FromSame
                          seed_engine.Abort) residual
                    else ok (core.result.Result.Err seed_engine.Abort.Order)
                  else ok (core.result.Result.Err seed_engine.Abort.Order)
                else
                  let i := alloc.vec.Vec.len self.pool.items
                  let i1 := alloc.vec.Vec.len self.pool.attempts
                  let held ← lift (core.num.Usize.saturating_add i i1)
                  let i2 := alloc.vec.Vec.len val1.attempts
                  let b3 ←
                    party.has_room held i2 self.share.group.profile.stages
                  if b3
                  then
                    let r3 ←
                      pool.Pool.admits self.pool self.limits val1 val.preparers
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      ok (core.result.Result.Ok (val, val1, val2))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (seed_engine.name.Request × items.Order ×
                        (alloc.vec.Vec Std.Usize)) (core.convert.FromSame
                        seed_engine.Abort) residual
                  else ok (core.result.Result.Err seed_engine.Abort.Order)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (seed_engine.name.Request × items.Order × (alloc.vec.Vec
              Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (seed_engine.name.Request × items.Order × (alloc.vec.Vec
            Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (seed_engine.name.Request × items.Order × (alloc.vec.Vec Std.Usize))
          (core.convert.FromSame seed_engine.Abort) residual

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::join]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.join
  (self : party.Party) (fresh : Array Std.U8 48#usize) (request : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let r ← party.Party.admit self request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (request1, order, places) := val
    let (o, o1) := core.option.Option.take self.salt
    match o with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with salt := o1 })
    | some salt =>
      let s := alloc.vec.Vec.deref self.pool.items
      let s1 := alloc.vec.Vec.deref places
      let r1 ←
        batch.Batch.start self.share self.keys salt request1 order s s1 fresh
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (batch1, out) := val1
        let s2 := alloc.vec.Vec.deref places
        let p ← pool.Pool.lock self.pool self.limits s2
        let i := alloc.vec.Vec.len order.attempts
        let i1 ← lift (UScalar.cast .U64 i)
        let i2 ← self.joined + i1
        ok (core.result.Result.Ok out,
          {
            self
              with
              salt := o1,
              work := (some { batch := (some batch1), order }),
              pool := p,
              joined := i2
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

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::abandon]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.abandon (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.fail self.pool self.limits
  ok { self with work := none, pool := p }

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::step]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.step
  (self : party.Party) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some w =>
    match w.batch with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
    | some batch1 =>
      let (out, batch2) ← batch.Batch.step batch1 self.share self.keys reply
      let b ← core.result.Result.is_err out
      if b
      then
        let self1 ←
          party.Party.abandon
            { self with work := (some { w with batch := (some batch2) }) }
        ok (out, self1)
      else
        ok (out,
          { self with work := (some { w with batch := (some batch2) }) })

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::waits_for_verdict]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.waits_for_verdict (self : party.Party) : Result Bool := do
  match self.work with
  | none => ok false
  | some w =>
    match w.batch with
    | none => ok false
    | some batch1 => batch.Batch.waits_for_verdict batch1

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::end]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.end
  (self : party.Party) (order : items.Order)
  (made : core.result.Result items.Made seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party)
  := do
  match made with
  | core.result.Result.Ok made1 =>
    let b ← pool.Pool.knows self.pool made1.digest
    if b
    then
      let p ← pool.Pool.fail self.pool self.limits
      ok (core.result.Result.Err seed_engine.Abort.Used,
        { self with pool := p })
    else
      let v ← items.Order.batches order
      let s := alloc.vec.Vec.deref v
      let b1 ←
        core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
          core.cmp.PartialEqU8) s made1.digest
      if b1
      then
        let p ← pool.Pool.fail self.pool self.limits
        ok (core.result.Result.Err seed_engine.Abort.Used,
          { self with pool := p })
      else
        let p ← pool.Pool.pass self.pool self.limits order made1
        ok (core.result.Result.Ok (), { self with pool := p })
  | core.result.Result.Err why =>
    let p ← pool.Pool.fail self.pool self.limits
    ok (core.result.Result.Err why, { self with pool := p })

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::verdict]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.verdict
  (self : party.Party) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some w =>
    match w.batch with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with work := o1 })
    | some batch1 =>
      let r ← batch.Batch.finish batch1 self.share reply
      party.Party.end { self with work := o1 } w.order r

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::withdraw]: loop body 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.Party.withdraw_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pool.Open)) (alloc.vec.Vec pool.Open))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice pool.Open)
        v i
    let v1 := index_mut_back { o1 with approved := none }
    ok (cont (iter1, v1))

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::withdraw]: loop 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.Party.withdraw_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open) :
  Result (alloc.vec.Vec pool.Open)
  := do
  loop
    (fun (iter1, v1) => party.Party.withdraw_loop.body iter1 v1)
    (iter, v)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::withdraw]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.withdraw (self : party.Party) : Result party.Party := do
  let i := alloc.vec.Vec.len self.pool.attempts
  let v ←
    party.Party.withdraw_loop { start := 0#usize, «end» := i }
      self.pool.attempts
  let p ← pool.Pool.close_flights { self.pool with attempts := v }
  ok { self with pool := p }

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::discard]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.discard (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.clear self.pool
  ok { self with work := none, pool := p }

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approve]: loop body 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.Party.approve_loop.body
  (self : party.Party)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (signers : alloc.vec.Vec Std.Usize)
  (names : Array (Array Std.U8 64#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v j
    let a1 ← sign.approval a names self.share.me j
    let a2 ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a1
    let s ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approve]: loop 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.Party.approve_loop
  (self : party.Party) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (signers : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8)
  (names : Array (Array Std.U8 64#usize) 4#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Party.approve_loop.body self z signers names
      iter1 out1)
    (iter, out)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approve]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.approve
  (self : party.Party) (approval : party.Approval) (asked : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let batch1 := Array.repeat 64#usize 0#u8
  let i := Slice.len asked
  if i != 68#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut batch1)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) asked
        { «end» := 64#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i1 ← Slice.index_usize asked 64#usize
    let i2 ← Slice.index_usize asked 65#usize
    let i3 ← Slice.index_usize asked 66#usize
    let i4 ← Slice.index_usize asked 67#usize
    let set ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i2, i3, i4 ]))
    let i5 ← core.num.U32.count_ones set
    let i6 ← lift (UScalar.cast .Usize i5)
    let i7 ← profile.Profile.t self.share.group.profile
    let (p, batch2, fits) ←
      if i6 = i7
      then
        do
        let i8 ← set >>> self.share.group.profile.n
        let batch3 := to_slice_mut_back s2
        ok (self.share.group.profile, batch3, decide (i8 = 0#u32))
      else
        let batch3 := to_slice_mut_back s2
        ok (self.share.group.profile, batch3, false)
    let fits1 ← if fits
                then ok (p.approvers > 0#usize)
                else ok false
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 approval.kid
        self.share.group.kid
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 approval.tr
          self.share.group.tr
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        if fits1
        then
          let i8 ← set >>> self.share.me
          let i9 ← lift (i8 &&& 1#u32)
          if i9 = 1#u32
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let signers ← seed_engine.program.members set
            let i10 := alloc.vec.Vec.len signers
            let out ←
              party.Party.approve_loop self { start := 0#usize, «end» := i10 }
                self.layer signers (alloc.vec.Vec.new Std.U8)
                (Array.make 4#usize [
                  self.share.group.kid, self.keys.name, batch2,
                  approval.message
                  ])
            ok (core.result.Result.Ok out)
        else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approvals]: loop body 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.Party.approvals_loop0.body
  (me : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (macs : Slice Std.U8) («from» : alloc.vec.Vec Std.Usize)
  (names : Array (Array Std.U8 64#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «from» i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «from» i
    let want ← sign.approval a names i2 me
    let s ← lift (Array.to_slice want)
    let i3 ← 32#usize * i
    let i4 ← i + 1#usize
    let i5 ← 32#usize * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) macs { start := i3, «end» := i5 }
    let b ← seed_engine.hash.same s s1
    ok (cont (iter1, good && b))

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approvals]: loop 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.Party.approvals_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (macs : Slice Std.U8) («from» : alloc.vec.Vec Std.Usize) (good : Bool)
  (names : Array (Array Std.U8 64#usize) 4#usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => party.Party.approvals_loop0.body me z macs «from»
      names iter1 good1)
    (iter, good)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approvals]: loop body 1:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.Party.approvals_loop1.body
  (a : Array Std.U8 64#usize) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pool.Open)) (alloc.vec.Vec pool.Open))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open) v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 o1.batch
        batch1
    if b
    then
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open) v
          i
      let b1 := core.option.Option.is_none o2.flight
      if b1
      then
        let (o3, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Open) v i
        let v1 := index_mut_back { o3 with approved := (some a) }
        ok (cont (iter1, v1))
      else ok (cont (iter1, v))
    else ok (cont (iter1, v))

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approvals]: loop 1:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.Party.approvals_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Open)
  (a : Array Std.U8 64#usize) (batch1 : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec pool.Open)
  := do
  loop
    (fun (iter1, v1) => party.Party.approvals_loop1.body a batch1 iter1 v1)
    (iter, v)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::approvals]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.approvals
  (self : party.Party) (approval : party.Approval) («at» : Std.Usize)
  (macs : Slice Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party)
  := do
  let «open» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.pool.attempts «at»
  let «from» ← seed_engine.program.members «open».approvers
  let b ← alloc.vec.Vec.is_empty Global «from»
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i := Slice.len macs
    let i1 := alloc.vec.Vec.len «from»
    let i2 ← 32#usize * i1
    if i < i2
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      let i3 ← lift («open».approvers &&& «open».signers)
      if i3 != 0#u32
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let i4 := alloc.vec.Vec.len «from»
        let good ←
          party.Party.approvals_loop0 { start := 0#usize, «end» := i4 }
            self.share.me self.layer macs «from» true
            (Array.make 4#usize [
              self.share.group.kid, self.keys.name, «open».batch,
              approval.message
              ])
        if good
        then
          let i5 := alloc.vec.Vec.len self.pool.attempts
          let v ←
            party.Party.approvals_loop1 { start := 0#usize, «end» := i5 }
              self.pool.attempts approval.message «open».batch
          let i6 := alloc.vec.Vec.len «from»
          let i7 ← 32#usize * i6
          ok (core.result.Result.Ok i7,
            { self with pool := { self.pool with attempts := v } })
        else ok (core.result.Result.Err seed_engine.Abort.Test, self)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::next]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.next
  (self : party.Party) («at» : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice pool.Open)
      self.pool.attempts «at»
  let (o1, o2) := core.option.Option.take o.flight
  match o1 with
  | none =>
    let v := index_mut_back { o with flight := o2 }
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with pool := { self.pool with attempts := v } }, out)
  | some f =>
    let number ← f.sent + 1#usize
    let v := index_mut_back { o with flight := o2 }
    let o3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open) v
        «at»
    let i ← self.share.group.profile.stages + 1#usize
    if number > i
    then
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.layer
      let s := alloc.vec.Vec.deref v1
      let o4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open) v
          «at»
      let s1 := alloc.vec.Vec.deref f.u
      let out1 ←
        sign.Step.release { signers := o3.signers, d := f.d, number }
          self.share s self.limits o4.data s1 out
      let p ← pool.Pool.close { self.pool with attempts := v } «at»
      ok (core.result.Result.Ok (), { self with pool := p }, out1)
    else
      let i1 ← self.share.group.profile.stages + 1#usize
      let i2 ← number % i1
      let (r, p) ← pool.Pool.spend { self.pool with attempts := v } «at» i2
      match r with
      | core.result.Result.Ok held =>
        let (p1, out1, p2, v1, i3) ←
          if number <= self.share.group.profile.stages
          then
            do
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
            let s := alloc.vec.Vec.deref v2
            let out2 ←
              sign.Step.block { signers := o3.signers, d := f.d, number }
                self.share s self.limits f.view held.item out
            ok (p, out2, f.own, f.u, held.item)
          else
            do
            let o4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                pool.Open) p.attempts «at»
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
            let s := alloc.vec.Vec.deref v2
            let (p3, out2) ←
              sign.Step.nonce { signers := o3.signers, d := f.d, number }
                self.share s self.limits f.view o4.data held.item out
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 held.item.own
            ok (p, out2, p3, v3, held.item)
        let b ← view.Limits.holds self.limits rule.SPEND
        let p3 ←
          if b
          then ok p1
          else
            do
            let v2 ← alloc.vec.Vec.push p1.items { held with item := i3 }
            ok { p1 with items := v2 }
        let (o4, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Open) p3.attempts «at»
        let v2 :=
          index_mut_back1
            {
              o4
                with
                flight :=
                  (some
                    { f with sent := number, waits := true, own := p2, u := v1
                    })
            }
        ok (core.result.Result.Ok (),
          { self with pool := { p3 with attempts := v2 } }, out1)
      | core.result.Result.Err why =>
        let p1 ← pool.Pool.close p «at»
        ok (core.result.Result.Err why, { self with pool := p1 }, out)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::reply]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.reply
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
    let common ← view.Limits.reply_bytes self.limits f.sent
    let (last, len) ←
      if f.sent > self.share.group.profile.stages
      then do
           let len1 ← common + 64#usize
           ok (true, len1)
      else ok (false, common)
    let i := Slice.len bytes
    if i < len
    then
      let v := index_mut_back o
      ok (core.result.Result.Err seed_engine.Abort.Malformed,
        { self with pool := { self.pool with attempts := v } })
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := common }
      let (r, v) ← view.View.take f.view self.limits f.sent s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
            { «end» := common }
        let a ← sign.next self.limits f.d s1
        if last
        then
          let i1 ← rule.TAGS
          let b ← view.Limits.holds self.limits i1
          if b
          then
            let i2 ← common + 32#usize
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := common, «end» := i2 }
            let r1 ← seed_engine.wire.take_f s2
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let i3 ← common + 32#usize
              let s3 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
                  { start := i3 }
              let k ← seed_engine.k.K.decode s3
              let b1 ← sign.check self.share self.limits v f.own (val1, k)
              if b1
              then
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
                  ok (core.result.Result.Ok len,
                    { self with pool := { self.pool with attempts := v1 } })
                else
                  let v1 :=
                    index_mut_back
                      {
                        o
                          with
                          flight :=
                            (some { f with view := v, d := a, waits := false })
                      }
                  let p ←
                    pool.Pool.close { self.pool with attempts := v1 } «at»
                  ok (core.result.Result.Ok len, { self with pool := p })
              else
                let v1 :=
                  index_mut_back
                    {
                      o
                        with
                        flight :=
                          (some { f with view := v, d := a, waits := false })
                    }
                let p ← pool.Pool.clear { self.pool with attempts := v1 }
                ok (core.result.Result.Err seed_engine.Abort.Test,
                  { self with pool := p })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Std.Usize (core.convert.FromSame seed_engine.Abort) residual
              let v1 :=
                index_mut_back
                  {
                    o
                      with
                      flight :=
                        (some { f with view := v, d := a, waits := false })
                  }
              ok (r2, { self with pool := { self.pool with attempts := v1 } })
          else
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
              ok (core.result.Result.Ok len,
                { self with pool := { self.pool with attempts := v1 } })
            else
              let v1 :=
                index_mut_back
                  {
                    o
                      with
                      flight :=
                        (some { f with view := v, d := a, waits := false })
                  }
              let p ← pool.Pool.close { self.pool with attempts := v1 } «at»
              ok (core.result.Result.Ok len, { self with pool := p })
        else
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
            ok (core.result.Result.Ok len,
              { self with pool := { self.pool with attempts := v1 } })
          else
            let v1 :=
              index_mut_back
                {
                  o
                    with
                    flight :=
                      (some { f with view := v, d := a, waits := false })
                }
            let p ← pool.Pool.close { self.pool with attempts := v1 } «at»
            ok (core.result.Result.Ok len, { self with pool := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame seed_engine.Abort) residual
        let v1 :=
          index_mut_back
            { o with flight := (some { f with view := v, waits := false }) }
        ok (r1, { self with pool := { self.pool with attempts := v1 } })

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::start]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.start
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
      let b2 ← pool.Open.allows «open» approval.message
      if b2
      then
        let d ← sign.first self.limits «open».batch «open».k approval.message
        let s := alloc.vec.Vec.deref «open».data.difference
        let view1 ← view.View.new self.limits s approval.mu
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
        let s1 := alloc.vec.Vec.deref v
        let out1 ←
          sign.Step.top { signers := «open».signers, d, number := 0#usize }
            self.share s1 self.limits «open».data out
        let (o, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Open) self.pool.attempts «at»
        let v1 :=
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
                      own := (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO),
                      u := (alloc.vec.Vec.new Std.U8)
                    })
            }
        ok (core.result.Result.Ok (),
          { self with pool := { self.pool with attempts := v1 } }, out1)
      else
        let i1 ← rule.APPROVALS
        let b3 ← view.Limits.holds self.limits i1
        if b3
        then ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
        else
          let d ← sign.first self.limits «open».batch «open».k approval.message
          let s := alloc.vec.Vec.deref «open».data.difference
          let view1 ← view.View.new self.limits s approval.mu
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
              32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
          let s1 := alloc.vec.Vec.deref v
          let out1 ←
            sign.Step.top { signers := «open».signers, d, number := 0#usize }
              self.share s1 self.limits «open».data out
          let (o, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              pool.Open) self.pool.attempts «at»
          let v1 :=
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
                        own := (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO),
                        u := (alloc.vec.Vec.new Std.U8)
                      })
              }
          ok (core.result.Result.Ok (),
            { self with pool := { self.pool with attempts := v1 } }, out1)
  else
    let b1 ← pool.Open.allows «open» approval.message
    if b1
    then
      let d ← sign.first self.limits «open».batch «open».k approval.message
      let s := alloc.vec.Vec.deref «open».data.difference
      let view1 ← view.View.new self.limits s approval.mu
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.layer
      let s1 := alloc.vec.Vec.deref v
      let out1 ←
        sign.Step.top { signers := «open».signers, d, number := 0#usize }
          self.share s1 self.limits «open».data out
      let (o, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pool.Open) self.pool.attempts «at»
      let v1 :=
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
                    own := (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO),
                    u := (alloc.vec.Vec.new Std.U8)
                  })
          }
      ok (core.result.Result.Ok (),
        { self with pool := { self.pool with attempts := v1 } }, out1)
    else
      let i ← rule.APPROVALS
      let b2 ← view.Limits.holds self.limits i
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
      else
        let d ← sign.first self.limits «open».batch «open».k approval.message
        let s := alloc.vec.Vec.deref «open».data.difference
        let view1 ← view.View.new self.limits s approval.mu
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
        let s1 := alloc.vec.Vec.deref v
        let out1 ←
          sign.Step.top { signers := «open».signers, d, number := 0#usize }
            self.share s1 self.limits «open».data out
        let (o, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            pool.Open) self.pool.attempts «at»
        let v1 :=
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
                      own := (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO),
                      u := (alloc.vec.Vec.new Std.U8)
                    })
            }
        ok (core.result.Result.Ok (),
          { self with pool := { self.pool with attempts := v1 } }, out1)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::in_turn]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.in_turn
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

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::entry]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.entry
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
    let i2 ←
      lift (UScalar.cast_fromBool .U8 (self.share.group.profile.approvers >
        0#usize))
    let i3 ← party.CLOSE + i2
    if i1 > i3
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 1#usize, «end» := 9#usize }
      let i4 ← Slice.index_usize bytes 9#usize
      let i5 ← lift (UScalar.cast .Usize i4)
      let o ← pool.Pool.attempt self.pool s i5
      match o with
      | none =>
        let i6 ← Slice.index_usize bytes 0#usize
        if i6 = party.CLOSE
        then ok (core.result.Result.Ok party.ENTRY, self, out)
        else ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
      | some «at» =>
        let i6 ← Slice.index_usize bytes 0#usize
        if i6 = party.CLOSE
        then
          let p ← pool.Pool.close self.pool «at»
          ok (core.result.Result.Ok party.ENTRY, { self with pool := p }, out)
        else
          let i7 ← Slice.index_usize bytes 0#usize
          if i7 = party.APPROVED
          then
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
                { start := party.ENTRY }
            let (r, self1) ← party.Party.approvals self approval «at» s1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let i8 ← party.ENTRY + val
              ok (core.result.Result.Ok i8, self1, out)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Std.Usize (core.convert.FromSame seed_engine.Abort) residual
              ok (r1, self1, out)
          else
            let i8 ← Slice.index_usize bytes 0#usize
            if i8 = party.START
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
              let i9 ← Slice.index_usize bytes 0#usize
              let b ← party.Party.in_turn self approval «at» (i9 = party.REPLY)
              if b
              then
                let i10 ← Slice.index_usize bytes 0#usize
                if i10 = party.REPLY
                then
                  let s1 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      bytes { start := party.ENTRY }
                  let (r, self1) ← party.Party.reply self «at» s1
                  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    let i11 ← party.ENTRY + val
                    ok (core.result.Result.Ok i11, self1, out)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r1 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Std.Usize (core.convert.FromSame seed_engine.Abort)
                        residual
                    ok (r1, self1, out)
                else
                  let (r, self1, out1) ← party.Party.next self «at» out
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
                ok (core.result.Result.Err seed_engine.Abort.Order, self, out)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::sign]: loop body 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.Party.sign_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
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
    let i := Slice.len entries
    if «at» < i
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entries
          { start := «at» }
      let (r, self1, out1) ←
        party.Party.entry self { kid := a, tr := a1, message := a2, mu := a3 }
          s out
      let (at1, state1) ←
        match r with
        | core.result.Result.Ok read =>
          do
          let at2 ← «at» + read
          ok (at2, state)
        | core.result.Result.Err why => ok («at», core.result.Result.Err why)
      let count1 ← count + 1#usize
      let b1 ← core.result.Result.is_ok state1
      if b1
      then
        if count1 = party.MOST_ENTRIES
        then
          let i1 := Slice.len entries
          if at1 < i1
          then
            ok (cont (self1, out1, at1, count1, core.result.Result.Err
              seed_engine.Abort.Malformed))
          else ok (cont (self1, out1, at1, count1, state1))
        else ok (cont (self1, out1, at1, count1, state1))
      else ok (cont (self1, out1, at1, count1, state1))
    else ok (done (self, out, state))
  else ok (done (self, out, state))

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::sign]: loop 0:
    Source: 'nunatak-cores/src/party.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.Party.sign_loop
  (self : party.Party) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (entries : Slice Std.U8) (out : alloc.vec.Vec Std.U8) («at» : Std.Usize)
  (count : Std.Usize) (state : core.result.Result Unit seed_engine.Abort) :
  Result (party.Party × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (self1, out1, at1, count1, state1) => party.Party.sign_loop.body a a1
      a2 a3 entries self1 out1 at1 count1 state1)
    (self, out, «at», count, state)

/-- [nunatak_cores::party::{nunatak_cores::party::Party}::sign]:
    Source: 'nunatak-cores/src/party.rs' -/
def _root_.nunatak_cores.party.Party.sign
  (self : party.Party) (approval : party.Approval) (entries : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 approval.kid
      self.share.group.kid
  let state ←
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      do
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 approval.tr
          self.share.group.tr
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Ok ())
  let (self1, out, state1) ←
    party.Party.sign_loop self approval.kid approval.tr approval.message
      approval.mu entries (alloc.vec.Vec.new Std.U8) 0#usize 0#usize state
  match state1 with
  | core.result.Result.Ok _ => ok (core.result.Result.Ok out, self1)
  | core.result.Result.Err why =>
    let p ← pool.Pool.close_flights self1.pool
    ok (core.result.Result.Err why, { self1 with pool := p })

end nunatak_cores
