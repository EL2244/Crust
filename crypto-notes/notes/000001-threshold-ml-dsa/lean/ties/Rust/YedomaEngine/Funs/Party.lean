-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.CountOnes
import Rust.YedomaEngine.Funs.Batch
import Rust.YedomaEngine.Funs.Give
import Rust.YedomaEngine.Funs.Sign
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::party::REPLY]
    Source: 'yedoma/src/party.rs' -/
@[global_simps, irreducible] def _root_.yedoma.party.REPLY : Std.U8 := 1#u8

/-- [yedoma::party::MOST_DROPPED]
    Source: 'yedoma/src/party.rs' -/
@[global_simps, irreducible] def _root_.yedoma.party.MOST_DROPPED : Std.Usize := 4096#usize

/-- [yedoma::party::MOST_HELD]
    Source: 'yedoma/src/party.rs' -/
@[global_simps, irreducible] def _root_.yedoma.party.MOST_HELD : Std.Usize := 4096#usize

/-- [yedoma::party::digests]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.digests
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
    let a ← seed_engine.hash.digest (Rust.toStr "yedoma/message") s1
    ok (some (val, a))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)) residual

/-- [yedoma::party::CLOSE]
    Source: 'yedoma/src/party.rs' -/
@[global_simps, irreducible] def _root_.yedoma.party.CLOSE : Std.U8 := 2#u8

/-- [yedoma::party::STACK]
    Source: 'yedoma/src/party.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.party.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [yedoma::party::{yedoma::party::Approval}::new]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Approval.new
  (group : key.Group) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option party.Approval)
  := do
  let o ← party.digests group ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (mu, message1) := val
    ok (some { kid := group.kid, tr := group.tr, mu, message := message1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Approval residual

/-- [yedoma::party::kind]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.kind
  (message : Slice Std.U8) :
  Result (core.result.Result Std.U8 seed_engine.Abort)
  := do
  let b ← core.slice.Slice.is_empty message
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let first ← Slice.index_usize message 0#usize
    let i := Slice.len message
    if (first > party.CLOSE) || ((first = party.CLOSE) && (i > 1#usize))
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else ok (core.result.Result.Ok first)

/-- [yedoma::party::holds]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.holds_loop.body
  (list : Slice Std.Usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list i
    ok (cont (iter1, out || (i1 = x)))

/-- [yedoma::party::holds]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.holds_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (x : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.holds_loop.body list x iter1 out1)
    (iter, out)

/-- [yedoma::party::holds]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.holds (list : Slice Std.Usize) (x : Std.Usize) : Result Bool := do
  let i := Slice.len list
  party.holds_loop { start := 0#usize, «end» := i } list x false

/-- [yedoma::party::alike]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.alike (a : sign.Request) (b : sign.Request) : Result Bool := do
  let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a.mu b.mu
  let b2 ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a.message
      b.message
  ok ((((a.online = b.online) && (a.approvers = b.approvers)) && b1) && b2)

/-- [yedoma::party::add_mac]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.add_mac_loop.body
  («at» : Std.Usize) (mac : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Array.index_usize mac b
    let i1 ← «at» + b
    let i2 ← Slice.index_usize out i1
    let i3 ← lift (i2 ^^^ i)
    let s ← Slice.update out i1 i3
    ok (cont (iter1, s))

/-- [yedoma::party::add_mac]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.add_mac_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  («at» : Std.Usize) (mac : Array Std.U8 32#usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.add_mac_loop.body «at» mac iter1 out1)
    (iter, out)

/-- [yedoma::party::add_mac]:
    Source: 'yedoma/src/party.rs' -/
@[reducible]
def _root_.yedoma.party.add_mac
  (out : Slice Std.U8) («at» : Std.Usize) (mac : Array Std.U8 32#usize) :
  Result (Slice Std.U8)
  := do
  party.add_mac_loop { start := 0#usize, «end» := 32#usize } out «at» mac

/-- [yedoma::party::together]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.together_loop.body
  (origins : Slice items.Origin) (online : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let o1 ← Slice.index_usize origins i
    let o2 ← Slice.index_usize origins 0#usize
    let i1 ← lift (~~~ o1.preparers)
    let i2 ← lift (online &&& i1)
    ok (cont (iter1, (good && ((o1.preparers = o2.preparers) && (i2 = 0#u32)))
      && ((o1.online = 0#u32) || (o1.online = online))))

/-- [yedoma::party::together]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.together_loop
  (iter : core.ops.range.Range Std.Usize) (origins : Slice items.Origin)
  (online : Std.U32) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => party.together_loop.body origins online iter1 good1)
    (iter, good)

/-- [yedoma::party::together]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.together
  (origins : Slice items.Origin) (online : Std.U32) : Result Bool := do
  let i := Slice.len origins
  party.together_loop { start := 0#usize, «end» := i } origins online true

/-- [yedoma::party::{yedoma::party::Party}::new]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.new
  (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result (core.result.Result party.Party seed_engine.Abort)
  := do
  let b ← profile.Profile.valid share.group.profile
  if b
  then
    let b1 ← key.Share.fits share keys
    if b1
    then
      let pool1 ← pool.Pool.Insts.CoreDefaultDefault.default
      let a := Array.repeat 2#usize 0#u64
      ok (core.result.Result.Ok
        {
          share,
          keys,
          limits := rule.Limits.ALL,
          salt := none,
          last := none,
          work := none,
          pool := pool1,
          flight := none,
          approved := none,
          joined := a,
          guards := (alloc.vec.Vec.new Std.U32)
        })
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::party::{yedoma::party::Party}::group]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.group (self : party.Party) : Result key.Group := do
  ok self.share.group

/-- [yedoma::party::{yedoma::party::Party}::held]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.held
  (self : party.Party) : Result (Array Std.Usize 3#usize) := do
  let i := alloc.vec.Vec.len self.pool.parts
  let i1 := alloc.vec.Vec.len self.pool.gates
  let i2 := alloc.vec.Vec.len self.pool.attempts
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [yedoma::party::{yedoma::party::Party}::joined]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.impl.joined
  (self : party.Party) : Result (Array Std.U64 2#usize) := do
  ok self.joined

/-- [yedoma::party::{yedoma::party::Party}::held_bytes]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.held_bytes (self : party.Party) : Result Std.Usize := do
  pool.Pool.bytes self.pool

/-- [yedoma::party::{yedoma::party::Party}::close]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.close (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.close_run self.pool
  ok { self with pool := p, flight := none }

/-- [yedoma::party::{yedoma::party::Party}::mend]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.mend (self : party.Party) : Result party.Party := do
  if self.pool.broken
  then party.Party.close self
  else ok self

/-- [yedoma::party::{yedoma::party::Party}::drop_listed]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.drop_listed_loop.body
  (dropped : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← 10#usize * i
    let i2 ← 10#usize * i
    let i3 ← i2 + 10#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) dropped { start := i1, «end» := i3 }
    let p ← pool.Pool.drop_named self.pool s
    ok (cont (iter1, { self with pool := p }))

/-- [yedoma::party::{yedoma::party::Party}::drop_listed]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.drop_listed_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (dropped : Slice Std.U8) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.drop_listed_loop.body dropped iter1
      self1)
    (iter, self)

/-- [yedoma::party::{yedoma::party::Party}::drop_listed]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.drop_listed
  (self : party.Party) (dropped : Slice Std.U8) : Result party.Party := do
  let i := Slice.len dropped
  let i1 ← i / 10#usize
  party.Party.drop_listed_loop { start := 0#usize, «end» := i1 } self dropped

/-- [yedoma::party::{yedoma::party::Party}::gave]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.gave
  (self : party.Party) (salt : Array Std.U8 64#usize) : Result Bool := do
  match self.last with
  | none => ok false
  | some last =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 last salt

/-- [yedoma::party::{yedoma::party::Party}::salt]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.impl.salt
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
        let self1 ← party.Party.drop_listed self dropped
        let self2 ← party.Party.mend self1
        let salt ←
          seed_engine.name.Salt.draw self2.keys self2.share.group.kid fresh
        let b2 ← seed_engine.sealed.Keys.sealed self2.keys
        let a ← seed_engine.name.Salt.impl.bytes salt
        let b3 ← party.Party.gave self2 a
        if (¬ b2) && b3
        then ok (core.result.Result.Err seed_engine.Abort.Used, self2)
        else
          let b4 ← seed_engine.sealed.Keys.sealed self2.keys
          if b4
          then
            let (r, k) ←
              seed_engine.name.Salt.sealed self2.keys self2.share.group.kid
                self2.share.setup fresh
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let out ← seed_engine.name.Salt.impl.bytes val
              let s ← lift (Array.to_slice out)
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
              ok (core.result.Result.Ok v,
                { self2 with keys := k, salt := (some val), last := (some out)
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, { self2 with keys := k })
          else
            let out ← seed_engine.name.Salt.impl.bytes salt
            let s ← lift (Array.to_slice out)
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            ok (core.result.Result.Ok v,
              { self2 with salt := (some salt), last := (some out) })
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [yedoma::party::{yedoma::party::Party}::news]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.news_loop.body
  (self : party.Party) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec items.New) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.New)) (alloc.vec.Vec items.New))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize places i
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) self.pool.parts i1
    let out1 ← alloc.vec.Vec.push out h.item.new
    ok (cont (iter1, out1))

/-- [yedoma::party::{yedoma::party::Party}::news]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.news_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (places : Slice Std.Usize) (out : alloc.vec.Vec items.New) :
  Result (alloc.vec.Vec items.New)
  := do
  loop
    (fun (iter1, out1) => party.Party.news_loop.body self places iter1 out1)
    (iter, out)

/-- [yedoma::party::{yedoma::party::Party}::news]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.news
  (self : party.Party) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec items.New)
  := do
  let i := Slice.len places
  let out := alloc.vec.Vec.with_capacity items.New i
  let i1 := Slice.len places
  party.Party.news_loop { start := 0#usize, «end» := i1 } self places out

/-- [yedoma::party::{yedoma::party::Party}::full]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.full (self : party.Party) : Result Bool := do
  let i := alloc.vec.Vec.len self.pool.parts
  let i1 := alloc.vec.Vec.len self.pool.gates
  let items1 ← lift (core.num.Usize.saturating_add i i1)
  let i2 := alloc.vec.Vec.len self.pool.attempts
  let i3 ← lift (core.num.Usize.saturating_add items1 i2)
  ok (i3 >= party.MOST_HELD)

/-- [yedoma::party::{yedoma::party::Party}::guarded]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.guarded
  (self : party.Party) (online : Std.U32) (preparers : Std.U32) :
  Result Bool
  := do
  let guards ← if online = 0#u32
               then ok preparers
               else ok online
  let b ← sealed.Profile.sealed self.share.group.profile
  if b
  then
    let i ← core.num.U32.count_ones guards
    let i1 ← lift (UScalar.cast .Usize i)
    if i1 = self.share.group.profile.n
    then ok true
    else
      let s := alloc.vec.Vec.deref self.guards
      core.slice.Slice.contains core.cmp.PartialEqU32 s guards
  else ok true

/-- [yedoma::party::{yedoma::party::Party}::admit]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.admit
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
      let b1 ← party.Party.full self
      if b1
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
            if val.outsiders != 0#u32
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              let s := alloc.vec.Vec.deref val.body
              let r2 ←
                items.Order.decode self.share.group.profile val.preparers s
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let b2 ← party.Party.guarded self val1.online val.preparers
                if b2
                then
                  let r3 ←
                    pool.Pool.admits self.pool self.limits val1 val.preparers
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let s1 := alloc.vec.Vec.deref val2
                    let v ← party.Party.news self s1
                    let s2 := alloc.vec.Vec.deref v
                    let r4 ← items.Order.fits val1 self.share.group.profile s2
                    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                    match cf4 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      ok (core.result.Result.Ok (val, val1, val2))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (seed_engine.name.Request × items.Order ×
                        (alloc.vec.Vec Std.Usize)) (core.convert.FromSame
                        seed_engine.Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (seed_engine.name.Request × items.Order × (alloc.vec.Vec
                      Std.Usize)) (core.convert.FromSame seed_engine.Abort)
                      residual
                else ok (core.result.Result.Err seed_engine.Abort.Order)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (seed_engine.name.Request × items.Order × (alloc.vec.Vec
                  Std.Usize)) (core.convert.FromSame seed_engine.Abort)
                  residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (seed_engine.name.Request × items.Order × (alloc.vec.Vec
              Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (seed_engine.name.Request × items.Order × (alloc.vec.Vec
            Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::party::{yedoma::party::Party}::admit_guards]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.admit_guards
  (self : party.Party) (sets : Slice Std.U32) : Result party.Party := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 sets
  ok { self with guards := v }

/-- [yedoma::party::{yedoma::party::Party}::enter]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.enter
  (self : party.Party) (batch1 : Option batch.Batch) (order : items.Order)
  (places : Slice Std.Usize) :
  Result party.Party
  := do
  let p ← pool.Pool.lock self.pool self.limits places
  let self1 ← party.Party.mend { self with pool := p }
  let i ← Array.index_usize self1.joined 0#usize
  let i1 ← i + 1#u64
  let i2 ← Array.index_usize self1.joined 1#usize
  let i3 := alloc.vec.Vec.len order.attempts
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← i2 + i4
  ok
    {
      self1
        with
        work := (some { batch := batch1, order }),
        joined := (Array.make 2#usize [ i1, i5 ])
    }

/-- [yedoma::party::{yedoma::party::Party}::join]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.join
  (self : party.Party) (request : Slice Std.U8) :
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
      let s := alloc.vec.Vec.deref self.pool.parts
      let s1 := alloc.vec.Vec.deref places
      let r1 ←
        batch.Batch.start self.share.group self.keys salt request1 order s s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (batch1, out) := val1
        let s2 := alloc.vec.Vec.deref places
        let self1 ←
          party.Party.enter { self with salt := o1 } (some batch1) order s2
        ok (core.result.Result.Ok out, self1)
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

/-- [yedoma::party::{yedoma::party::Party}::abandon]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.abandon (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.fail self.pool self.limits
  ok { self with work := none, pool := p }

/-- [yedoma::party::{yedoma::party::Party}::step]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.step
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
      let (out, batch2) ←
        batch.Batch.step batch1 self.share.group self.keys reply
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

/-- [yedoma::party::{yedoma::party::Party}::waits_for_verdict]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.waits_for_verdict (self : party.Party) : Result Bool := do
  match self.work with
  | none => ok false
  | some w =>
    match w.batch with
    | none => ok false
    | some batch1 => batch.Batch.waits_for_verdict batch1

/-- [yedoma::party::{yedoma::party::Party}::end]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.end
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
      let p ← pool.Pool.pass self.pool self.limits order made1
      ok (core.result.Result.Ok (), { self with pool := p })
  | core.result.Result.Err why =>
    let p ← pool.Pool.fail self.pool self.limits
    ok (core.result.Result.Err why, { self with pool := p })

/-- [yedoma::party::{yedoma::party::Party}::verdict]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.verdict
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
      let r ← batch.Batch.finish batch1 reply
      party.Party.end { self with work := o1 } w.order r

/-- [yedoma::party::{yedoma::party::Party}::withdraw]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.withdraw (self : party.Party) : Result party.Party := do
  party.Party.close { self with approved := none }

/-- [yedoma::party::{yedoma::party::Party}::discard]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.discard (self : party.Party) : Result party.Party := do
  let p ← pool.Pool.Insts.CoreDefaultDefault.default
  ok { self with work := none, pool := p, flight := none, approved := none }

/-- [yedoma::party::{yedoma::party::Party}::present]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.present
  (self : party.Party) (f : party.Flight) : Result (Option Std.Usize) := do
  if f.script.begun > 0#usize
  then
    let s := alloc.vec.Vec.deref self.pool.gates
    let i ← sign.Script.gate f.script
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Name)
        f.request.gates i
    pool.find s n
  else ok none

/-- [yedoma::party::{yedoma::party::Party}::give]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.give
  (self : party.Party) (f : party.Flight)
  (places : Slice (Std.Usize × Std.Usize)) :
  Result (party.Party × party.Flight)
  := do
  let s ← seed_engine.keys.Terms.small self.keys.terms
  let o ← party.Party.present self f
  match o with
  | none =>
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U32))
    let r ← give.give self.share s.m f.script self.pool places s1 f.run
    ok (self, { f with run := r })
  | some g =>
    let (p, b) ←
      if f.script.spend_gate
      then
        do
        let i ← rule.SPEND_GATE
        let b1 ← rule.Limits.holds self.limits i
        let p1 ←
          if b1
          then
            do
            let (h, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (pool.Held items.Gate)) self.pool.gates g
            let v := index_mut_back { h with state := pool.State.Spent }
            ok { self.pool with gates := v }
          else ok self.pool
        ok (p1, true)
      else ok (self.pool, false)
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) p.gates g
    let s1 := alloc.vec.Vec.deref h.item.m
    let r ←
      give.give self.share s.m { f.script with spend_gate := b } p places s1
        f.run
    ok ({ self with pool := p },
      { f with script := { f.script with spend_gate := b }, run := r })

/-- [yedoma::party::{yedoma::party::Party}::spend]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.spend_loop.body
  (places : Slice (Std.Usize × Std.Usize)) (listed : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some a =>
    let b ← party.holds listed a
    if b
    then
      let b1 ← rule.Limits.holds self.limits rule.SPEND_KEPT
      if b1
      then
        let (_, i) ← Slice.index_usize places a
        let (h, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (pool.Held items.Part)) self.pool.parts i
        let v := index_mut_back { h with state := pool.State.Spent }
        ok (cont (iter1, { self with pool := { self.pool with parts := v } }))
      else ok (cont (iter1, self))
    else ok (cont (iter1, self))

/-- [yedoma::party::{yedoma::party::Party}::spend]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.spend_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (places : Slice (Std.Usize × Std.Usize)) (listed : Slice Std.Usize) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.spend_loop.body places listed iter1
      self1)
    (iter, self)

/-- [yedoma::party::{yedoma::party::Party}::spend]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.spend
  (self : party.Party) (places : Slice (Std.Usize × Std.Usize))
  (listed : Slice Std.Usize) :
  Result party.Party
  := do
  let i := Slice.len places
  party.Party.spend_loop { start := 0#usize, «end» := i } self places listed

/-- [yedoma::party::{yedoma::party::Party}::place]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.place
  (self : party.Party) («name» : items.Name) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let o ← pool.Pool.attempt self.pool «name»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.pool.parts
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        self.pool.attempts val
    let o1 ← pool.find s a.kept
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => ok (some (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.Usize × Std.Usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.Usize × Std.Usize) residual

/-- [yedoma::party::{yedoma::party::Party}::places]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.places_loop.body
  (self : party.Party) (names : Slice items.Name)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let n ← Slice.index_usize names a
    let o1 ← party.Party.place self n
    let i := alloc.vec.Vec.len out
    match o1 with
    | none => ok (cont (iter1, out))
    | some «at» =>
      if i = a
      then let out1 ← alloc.vec.Vec.push out «at»
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [yedoma::party::{yedoma::party::Party}::places]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.places_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (names : Slice items.Name) (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => party.Party.places_loop.body self names iter1 out1)
    (iter, out)

/-- [yedoma::party::{yedoma::party::Party}::places]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.places
  (self : party.Party) (names : Slice items.Name) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := Slice.len names
  let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) i
  let i1 := Slice.len names
  party.Party.places_loop { start := 0#usize, «end» := i1 } self names out

/-- [yedoma::party::{yedoma::party::Party}::send]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.send
  (self : party.Party) (f : party.Flight) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let s := alloc.vec.Vec.deref f.request.attempts
  let places ← party.Party.places self s
  let s1 := alloc.vec.Vec.deref places
  let s2 := alloc.vec.Vec.deref f.script.spend
  let self1 ← party.Party.spend self s1 s2
  let i := alloc.vec.Vec.len places
  let i1 := alloc.vec.Vec.len f.request.attempts
  if i < i1
  then ok (core.result.Result.Err seed_engine.Abort.Used, self1)
  else
    let s3 := alloc.vec.Vec.deref places
    let (self2, f1) ← party.Party.give self1 f s3
    let (r, r1) ← seed_engine.run.Run.send f1.run self2.keys
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        sign.Stage.Insts.CoreCmpPartialEqStage.eq f1.script.stage
          sign.Stage.Release
      if b
      then
        let self3 ← party.Party.close { self2 with approved := none }
        ok (core.result.Result.Ok val, self3)
      else
        ok (core.result.Result.Ok val,
          { self2 with flight := (some { f1 with run := r1 }) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2, self2)

/-- [yedoma::party::{yedoma::party::Party}::macs]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.macs_loop.body
  (self : party.Party) (k : seed_engine.keys.Keys) (a : Array Std.U8 64#usize)
  (send : Bool) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (mac : Array Std.U8 32#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (alloc.vec.Vec Std.U8)) ((Array Std.U8 32#usize) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (mac, out))
  | some i =>
    let ends ←
      if send
      then
        do
        let i1 ← lift (UScalar.cast .U8 self.share.me)
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            others i
        let i3 ← lift (UScalar.cast .U8 i2)
        ok (Array.make 2#usize [ i1, i3 ] : Array Std.U8 2#usize)
      else
        do
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            others i
        let i2 ← lift (UScalar.cast .U8 i1)
        let i3 ← lift (UScalar.cast .U8 self.share.me)
        ok (Array.make 2#usize [ i2, i3 ] : Array Std.U8 2#usize)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice ends)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut mac)
    let s4 ← seed_engine.keys.Keys.pair k i1 (Rust.toStr "yedoma/approve") s2 s3
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i2 ← 32#usize * i
    let i3 ← lift (UScalar.cast_fromBool .Usize send)
    let i4 ← i2 * i3
    let mac1 := to_slice_mut_back s4
    let s6 ← party.add_mac s5 i4 mac1
    let out1 := deref_mut_back s6
    ok (cont (iter1, mac1, out1))

/-- [yedoma::party::{yedoma::party::Party}::macs]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.macs_loop
  (self : party.Party) (iter : core.ops.range.Range Std.Usize)
  (k : seed_engine.keys.Keys) (a : Array Std.U8 64#usize) (send : Bool)
  (mac : Array Std.U8 32#usize) (others : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Array Std.U8 32#usize) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, mac1, out1) => party.Party.macs_loop.body self k a send others
      iter1 mac1 out1)
    (iter, mac, out)

/-- [yedoma::party::{yedoma::party::Party}::macs]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.macs
  (self : party.Party) (f : party.Flight) (send : Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let mac := Array.repeat 32#usize 0#u8
  let set ← if send
            then ok f.request.online
            else ok f.request.approvers
  let i ← 1#u32 <<< self.share.me
  let i1 ← lift (~~~ i)
  let i2 ← lift (set &&& i1)
  let others ← seed_engine.program.members i2
  let i3 ←
    if send
    then let i4 := alloc.vec.Vec.len others
         32#usize * i4
    else ok 32#usize
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let i4 := alloc.vec.Vec.len others
  let (mac1, out1) ←
    party.Party.macs_loop self { start := 0#usize, «end» := i4 } self.keys
      f.name send mac others out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) mac1
  ok out1

/-- [yedoma::party::{yedoma::party::Party}::ask]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.ask
  (self : party.Party) (f : party.Flight) :
  Result ((alloc.vec.Vec Std.U8) × party.Party)
  := do
  let i ← f.request.approvers >>> self.share.me
  let i1 ← lift (i &&& 1#u32)
  let out ←
    if i1 = 1#u32
    then party.Party.macs self f true
    else ok (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref out
  ct.open_slice core.marker.CopyU8 s
  ok (out, { self with flight := (some f) })

/-- [yedoma::party::{yedoma::party::Party}::streams]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.streams_loop.body
  (self : party.Party) (facts : Slice sign.Facts)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← rule.LABELS
    let b ← rule.Limits.holds self.limits i1
    let index ←
      if b
      then
        do
        let f ← Slice.index_usize facts i
        Array.index_usize f.index 0#usize
      else ok 0#usize
    let f ← Slice.index_usize facts i
    let i2 ← lift (UScalar.cast .U16 index)
    let a ← seed_engine.name.item f.rid i2
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [yedoma::party::{yedoma::party::Party}::streams]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.streams_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (facts : Slice sign.Facts) (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => party.Party.streams_loop.body self facts iter1 out1)
    (iter, out)

/-- [yedoma::party::{yedoma::party::Party}::streams]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.streams
  (self : party.Party) (facts : Slice sign.Facts) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len facts
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len facts
  party.Party.streams_loop { start := 0#usize, «end» := i1 } self facts out

/-- [yedoma::party::{yedoma::party::Party}::facts]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.facts
  (self : party.Party) («at» : Std.Usize) :
  Result (core.result.Result sign.Facts seed_engine.Abort)
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
      self.pool.attempts «at»
  let s := alloc.vec.Vec.deref self.pool.parts
  let o ← pool.find s a.kept
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used)
  | some k =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) self.pool.parts k
    ok (core.result.Result.Ok
      {
        rid := a.low.origin.rid,
        index :=
          (Array.make 3#usize [
            a.low.origin.index, h.item.origin.index, a.fresh.origin.index
            ]),
        bits :=
          (Array.make 3#usize [
            a.low.near.slot, h.item.near.slot, a.fresh.near.slot
            ]),
        long := (Array.make 2#usize [ h.item.new.slot, a.fresh.new.slot ])
      })

/-- [yedoma::party::{yedoma::party::Party}::all_facts]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.all_facts_loop.body
  (self : party.Party) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec sign.Facts)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sign.Facts) × Bool) ((alloc.vec.Vec sign.Facts) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some i =>
    let i1 ← Slice.index_usize places i
    let r ← party.Party.facts self i1
    match r with
    | core.result.Result.Ok facts =>
      let out1 ← alloc.vec.Vec.push out facts
      ok (cont (iter1, out1, good))
    | core.result.Result.Err _ => ok (cont (iter1, out, false))

/-- [yedoma::party::{yedoma::party::Party}::all_facts]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.all_facts_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (places : Slice Std.Usize) (out : alloc.vec.Vec sign.Facts) (good : Bool) :
  Result ((alloc.vec.Vec sign.Facts) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => party.Party.all_facts_loop.body self places
      iter1 out1 good1)
    (iter, out, good)

/-- [yedoma::party::{yedoma::party::Party}::all_facts]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.all_facts
  (self : party.Party) (places : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec sign.Facts) seed_engine.Abort)
  := do
  let i := Slice.len places
  let out := alloc.vec.Vec.with_capacity sign.Facts i
  let i1 := Slice.len places
  let (out1, good) ←
    party.Party.all_facts_loop { start := 0#usize, «end» := i1 } self places
      out true
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Used)

/-- [yedoma::party::{yedoma::party::Party}::open]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.open
  (self : party.Party) (request : sign.Request) (places : Slice Std.Usize) :
  Result (core.result.Result party.Flight seed_engine.Abort)
  := do
  let r ← party.Party.all_facts self places
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let names ← party.Party.streams self s
    let «name» ← sign.Request.name request self.share.group.kid self.keys.name
    let b := core.option.Option.is_none request.approved
    let s1 := alloc.vec.Vec.deref val
    let r1 ←
      sign.Script.new self.share.group self.keys.terms request s1 self.limits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (script, plan) := val1
      let s2 := alloc.vec.Vec.deref names
      let r2 ← seed_engine.run.after.Run.open self.keys «name» s2 plan
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok
          {
            request,
            «name»,
            script,
            run := val2,
            asks := (self.share.group.profile.approval && b)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          party.Flight (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        party.Flight (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Flight (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::party::{yedoma::party::Party}::claim]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.claim_loop0.body
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize places i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pool.Attempt) self.pool.attempts i1
    let v := index_mut_back { a with started := true }
    ok (cont (iter1, { self with pool := { self.pool with attempts := v } }))

/-- [yedoma::party::{yedoma::party::Party}::claim]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.claim_loop0
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (places : Slice Std.Usize) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.claim_loop0.body places iter1 self1)
    (iter, self)

/-- [yedoma::party::{yedoma::party::Party}::claim]: loop body 1:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.claim_loop1.body
  (locks : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize locks i
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) self.pool.gates i1
    let v := index_mut_back { h with state := pool.State.Locked }
    ok (cont (iter1, { self with pool := { self.pool with gates := v } }))

/-- [yedoma::party::{yedoma::party::Party}::claim]: loop 1:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.claim_loop1
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (locks : Slice Std.Usize) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.claim_loop1.body locks iter1 self1)
    (iter, self)

/-- [yedoma::party::{yedoma::party::Party}::claim]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.claim
  (self : party.Party) (places : Slice Std.Usize) (locks : Slice Std.Usize) :
  Result party.Party
  := do
  let i := Slice.len places
  let self1 ←
    party.Party.claim_loop0 { start := 0#usize, «end» := i } self places
  let i1 := Slice.len locks
  party.Party.claim_loop1 { start := 0#usize, «end» := i1 } self1 locks

/-- [yedoma::party::{yedoma::party::Party}::note_gates]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.note_gates_loop.body
  (self : party.Party) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (names : alloc.vec.Vec items.Name)
  (origins : alloc.vec.Vec items.Origin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Name) × (alloc.vec.Vec items.Origin)) ((alloc.vec.Vec items.Name) ×
    (alloc.vec.Vec items.Origin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, origins))
  | some i =>
    let i1 ← Slice.index_usize places i
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) self.pool.gates i1
    let names1 ← alloc.vec.Vec.push names h.name
    let i2 ← Slice.index_usize places i
    let h1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) self.pool.gates i2
    let origins1 ← alloc.vec.Vec.push origins h1.item.origin
    ok (cont (iter1, names1, origins1))

/-- [yedoma::party::{yedoma::party::Party}::note_gates]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.note_gates_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (places : Slice Std.Usize) (names : alloc.vec.Vec items.Name)
  (origins : alloc.vec.Vec items.Origin) :
  Result ((alloc.vec.Vec items.Name) × (alloc.vec.Vec items.Origin))
  := do
  loop
    (fun (iter1, names1, origins1) => party.Party.note_gates_loop.body self
      places iter1 names1 origins1)
    (iter, names, origins)

/-- [yedoma::party::{yedoma::party::Party}::note_gates]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.note_gates
  (self : party.Party) (places : Slice Std.Usize)
  (names : alloc.vec.Vec items.Name) (origins : alloc.vec.Vec items.Origin) :
  Result ((alloc.vec.Vec items.Name) × (alloc.vec.Vec items.Origin))
  := do
  let i := Slice.len places
  party.Party.note_gates_loop { start := 0#usize, «end» := i } self places
    names origins

/-- [yedoma::party::{yedoma::party::Party}::note_attempts]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.note_attempts_loop.body
  (self : party.Party) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (names : alloc.vec.Vec items.Name)
  (origins : alloc.vec.Vec items.Origin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Name) × (alloc.vec.Vec items.Origin)) ((alloc.vec.Vec items.Name) ×
    (alloc.vec.Vec items.Origin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, origins))
  | some i =>
    let i1 ← Slice.index_usize places i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        self.pool.attempts i1
    let names1 ← alloc.vec.Vec.push names a.name
    let i2 ← Slice.index_usize places i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        self.pool.attempts i2
    let origins1 ← alloc.vec.Vec.push origins a1.low.origin
    ok (cont (iter1, names1, origins1))

/-- [yedoma::party::{yedoma::party::Party}::note_attempts]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.note_attempts_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (places : Slice Std.Usize) (names : alloc.vec.Vec items.Name)
  (origins : alloc.vec.Vec items.Origin) :
  Result ((alloc.vec.Vec items.Name) × (alloc.vec.Vec items.Origin))
  := do
  loop
    (fun (iter1, names1, origins1) => party.Party.note_attempts_loop.body self
      places iter1 names1 origins1)
    (iter, names, origins)

/-- [yedoma::party::{yedoma::party::Party}::note_attempts]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.note_attempts
  (self : party.Party) (places : Slice Std.Usize)
  (names : alloc.vec.Vec items.Name) (origins : alloc.vec.Vec items.Origin) :
  Result ((alloc.vec.Vec items.Name) × (alloc.vec.Vec items.Origin))
  := do
  let i := Slice.len places
  party.Party.note_attempts_loop { start := 0#usize, «end» := i } self places
    names origins

/-- [yedoma::party::{yedoma::party::Party}::named]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.named
  (self : party.Party) (short : Slice Std.U8) (gate : Bool)
  (listed : Slice Std.Usize) :
  Result (core.result.Result Std.Usize seed_engine.Abort)
  := do
  let found ←
    if gate
    then pool.Pool.first_gate self.pool short
    else pool.Pool.first_attempt self.pool short
  match found with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used)
  | some k =>
    let b ← party.holds listed k
    if b
    then
      let i ← rule.TWICE
      let b1 ← rule.Limits.holds self.limits i
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else ok (core.result.Result.Ok k)
    else ok (core.result.Result.Ok k)

/-- [yedoma::party::{yedoma::party::Party}::all_named]: loop body 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop_body]
def _root_.yedoma.party.Party.all_named_loop.body
  (self : party.Party) (b : Slice Std.U8) («at» : Std.Usize) (gate : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (Option seed_engine.Abort)) ((alloc.vec.Vec Std.Usize) ×
    (Option seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fault))
  | some i =>
    let b1 := core.option.Option.is_none fault
    if b1
    then
      let i1 ← 10#usize * i
      let i2 ← «at» + i1
      let i3 ← i + 1#usize
      let i4 ← 10#usize * i3
      let i5 ← «at» + i4
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i2, «end» := i5 }
      let s1 := alloc.vec.Vec.deref out
      let r ← party.Party.named self s gate s1
      match r with
      | core.result.Result.Ok k =>
        let out1 ← alloc.vec.Vec.push out k
        ok (cont (iter1, out1, fault))
      | core.result.Result.Err why => ok (cont (iter1, out, some why))
    else ok (cont (iter1, out, fault))

/-- [yedoma::party::{yedoma::party::Party}::all_named]: loop 0:
    Source: 'yedoma/src/party.rs' -/
@[rust_loop]
def _root_.yedoma.party.Party.all_named_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (b : Slice Std.U8) («at» : Std.Usize) (gate : Bool)
  (out : alloc.vec.Vec Std.Usize) (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec Std.Usize) × (Option seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, fault1) => party.Party.all_named_loop.body self b «at»
      gate iter1 out1 fault1)
    (iter, out, fault)

/-- [yedoma::party::{yedoma::party::Party}::all_named]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.all_named
  (self : party.Party) (b : Slice Std.U8) («at» : Std.Usize)
  (count1 : Std.Usize) (gate : Bool) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) seed_engine.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize count1
  let (out1, fault) ←
    party.Party.all_named_loop { start := 0#usize, «end» := count1 } self b
      «at» gate out none
  match fault with
  | none => ok (core.result.Result.Ok out1)
  | some why => ok (core.result.Result.Err why)

/-- [yedoma::party::{yedoma::party::Party}::kept]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.kept
  (self : party.Party) (r : sign.Request) (named : Bool) :
  Result (core.result.Result (Option (Array Std.U8 64#usize))
    seed_engine.Abort)
  := do
  if named
  then
    match self.approved with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some old =>
      let (a, r1) := old
      let b ← party.alike r1 r
      let i ← rule.KEPT_APPROVAL
      let b1 ← rule.Limits.holds self.limits i
      if b || (¬ b1)
      then ok (core.result.Result.Ok (some a))
      else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Ok none)

/-- [yedoma::party::{yedoma::party::Party}::sets]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.sets
  (self : party.Party) (online : Std.U32) (approvers : Std.U32) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let i ← core.num.U32.count_ones online
  let i1 ← lift (UScalar.cast .Usize i)
  let good : Bool ←
    if i1 = self.share.group.profile.t
    then
      do
      let i2 ← core.num.U32.count_ones approvers
      let i3 ← lift (UScalar.cast .Usize i2)
      if i3 = self.share.group.profile.approvers
      then
        let i4 ← lift (~~~ online)
        let i5 ← lift (approvers &&& i4)
        if i5 = 0#u32
        then
          let i6 ← online >>> self.share.me
          let i7 ← lift (i6 &&& 1#u32)
          ok (i7 = 1#u32)
        else
          let i6 ← rule.INSIDE
          let b ← rule.Limits.holds self.limits i6
          if b
          then ok false
          else
            let i7 ← online >>> self.share.me
            let i8 ← lift (i7 &&& 1#u32)
            ok (i8 = 1#u32)
      else ok false
    else ok false
  if good
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::party::{yedoma::party::Party}::request]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.request
  (self : party.Party) (b : Slice Std.U8) :
  Result (core.result.Result (sign.Request × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)) seed_engine.Abort)
  := do
  let r ← sign.Head.of b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (count1, gates1) := val.counts
    let r1 ← party.Party.sets self val.request.online val.request.approvers
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← party.Party.kept self val.request val.kept
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r3 ← party.Party.all_named self b party.HEAD count1 false
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i ← 10#usize * count1
          let i1 ← party.HEAD + i
          let r4 ← party.Party.all_named self b i1 gates1 true
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s := alloc.vec.Vec.deref val2
            let (v, origins) ←
              party.Party.note_attempts self s val.request.attempts
                (alloc.vec.Vec.new items.Origin)
            let s1 := alloc.vec.Vec.deref val3
            let (v1, origins1) ←
              party.Party.note_gates self s1 val.request.gates origins
            let s2 := alloc.vec.Vec.deref origins1
            let good ← party.together s2 val.request.online
            let i2 ← rule.SETS
            let b1 ← rule.Limits.holds self.limits i2
            if good || (¬ b1)
            then
              ok (core.result.Result.Ok
                ({
                   val.request
                     with
                     approved := val1, attempts := v, gates := v1
                 }, val2, val3))
            else ok (core.result.Result.Err seed_engine.Abort.Used)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (sign.Request × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
              Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (sign.Request × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
            Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sign.Request × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
          Std.Usize)) (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sign.Request × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sign.Request × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
      (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::party::{yedoma::party::Party}::approves]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.approves
  (self : party.Party) (approval : Option party.Approval)
  (request : sign.Request) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let (request1, good) ←
    match approval with
    | none => ok (request, false)
    | some a =>
      do
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a.kid
          self.share.group.kid
      if b
      then
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            a.tr self.share.group.tr
        if b1
        then
          let b2 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
              a.mu request.mu
          let b3 : Bool ←
            if b2
            then
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                a.message request.message
            else ok false
          ok (request, b3)
        else ok (request, false)
      else ok (request, false)
  let i ← request1.approvers >>> self.share.me
  let i1 ← lift (i &&& 1#u32)
  if good
  then ok (core.result.Result.Ok ())
  else
    if i1 = 0#u32
    then ok (core.result.Result.Ok ())
    else
      let i2 ← rule.APPROVES
      let b ← rule.Limits.holds self.limits i2
      if b
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Ok ())

/-- [yedoma::party::{yedoma::party::Party}::start]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.start
  (self : party.Party) (approval : Option party.Approval)
  (bytes : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let r ← party.Party.request self bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (request, places, locks) := val
    let r1 ← party.Party.approves self approval request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref places
      let r2 ← party.Party.open self request s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 := alloc.vec.Vec.deref places
        let s2 := alloc.vec.Vec.deref locks
        let self1 ← party.Party.claim self s1 s2
        if val1.asks
        then
          let (v, self2) ← party.Party.ask self1 val1
          ok (core.result.Result.Ok v, self2)
        else party.Party.send self1 val1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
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

/-- [yedoma::party::{yedoma::party::Party}::summed]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.summed
  (self : party.Party) (f : party.Flight) (message : Slice Std.U8) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let i := Slice.len message
  if i != 33#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let v ← party.Party.macs self f false
    let sum ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
        { start := 1#usize }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sum
    let s1 := alloc.vec.Vec.deref v1
    let b ← seed_engine.hash.same s s1
    if b
    then ok (core.result.Result.Ok ())
    else
      let i1 ← rule.MACS
      let b1 ← rule.Limits.holds self.limits i1
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Test)
      else ok (core.result.Result.Ok ())

/-- [yedoma::party::{yedoma::party::Party}::advance]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.advance
  (self : party.Party) (f : party.Flight) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Flight)
  := do
  let (r, r1) ← seed_engine.run.Run.take f.run self.keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, s) ←
      sign.Script.next seed_engine.run.Run.Insts.YedomaSignShown f.script
        self.share.group r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | sign.Flow.Send o =>
        match o with
        | none =>
          ok (core.result.Result.Ok (), { f with script := s, run := r1 })
        | some plan =>
          let (r3, r4) ← seed_engine.run.after.Run.grow r1 self.keys plan
          ok (r3, { f with script := s, run := r4 })
      | sign.Flow.Close =>
        ok (core.result.Result.Err seed_engine.Abort.Test,
          { f with script := s, run := r1 })
      | sign.Flow.Released =>
        ok (core.result.Result.Err seed_engine.Abort.Test,
          { f with script := s, run := r1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r3, { f with script := s, run := r1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r2, { f with run := r1 })

/-- [yedoma::party::{yedoma::party::Party}::reply]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.reply
  (self : party.Party) (approval : Option party.Approval)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (o, o1) := core.option.Option.take self.flight
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with flight := o1 })
  | some f =>
    let r ← party.Party.approves { self with flight := o1 } approval f.request
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      if f.asks
      then
        let r1 ← party.Party.summed { self with flight := o1 } f message
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r2 ← sign.Request.Insts.CoreCloneClone.clone f.request
          party.Party.send
            { self with flight := o1, approved := (some (f.name, r2)) }
            { f with asks := false }
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, { self with flight := o1 })
      else
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
            { start := 1#usize }
        let (r1, f1) ← party.Party.advance { self with flight := o1 } f s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          party.Party.send { self with flight := o1 } f1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, { self with flight := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, { self with flight := o1 })

/-- [yedoma::party::{yedoma::party::Party}::answer]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.answer
  (self : party.Party) (approval : Option party.Approval)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let r ← party.kind message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val = party.REPLY
    then party.Party.reply self approval message
    else
      let self1 ← party.Party.close self
      if val = party.CLOSE
      then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
      else party.Party.start self1 approval message
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [yedoma::party::{yedoma::party::Party}::sign]:
    Source: 'yedoma/src/party.rs' -/
def _root_.yedoma.party.Party.sign
  (self : party.Party) (approval : Option party.Approval)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (out, self1) ← party.Party.answer self approval message
  let b ← core.result.Result.is_err out
  if b
  then let self2 ← party.Party.close self1
       ok (out, self2)
  else ok (out, self1)

end yedoma
