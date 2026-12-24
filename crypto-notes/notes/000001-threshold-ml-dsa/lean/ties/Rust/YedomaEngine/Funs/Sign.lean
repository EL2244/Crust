-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.VecClear
import Rust.YedomaEngine.Funs.AllocSrcVecMod
import Rust.YedomaEngine.Funs.SeedEngineSrcProgram
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::sign::{impl yedoma::sign::Shown for seed_engine::run::Run}::residues]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.seed_engine.run.Run.Insts.YedomaSignShown.residues
  (self : seed_engine.run.Run) (p : seed_engine.program.Public) :
  Result (Slice Std.U32)
  := do
  seed_engine.run.Run.public_residues self p

/-- [yedoma::sign::{impl yedoma::sign::Shown for seed_engine::run::Run}::bits]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.seed_engine.run.Run.Insts.YedomaSignShown.bits
  (self : seed_engine.run.Run) (p : seed_engine.program.Public) :
  Result (Slice Std.U64)
  := do
  seed_engine.run.Run.public_bits self p

/-- Trait implementation: [yedoma::sign::{impl yedoma::sign::Shown for seed_engine::run::Run}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.seed_engine.run.Run.Insts.YedomaSignShown : sign.Shown seed_engine.run.Run
  := {
  bits := seed_engine.run.Run.Insts.YedomaSignShown.bits
  residues := seed_engine.run.Run.Insts.YedomaSignShown.residues
}

/-- [yedoma::sign::{impl yedoma::sign::Shown for seed_engine::relay::Relay}::residues]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.seed_engine.relay.Relay.Insts.YedomaSignShown.residues
  (self : seed_engine.relay.Relay) (p : seed_engine.program.Public) :
  Result (Slice Std.U32)
  := do
  seed_engine.relay.Relay.public_residues self p

/-- [yedoma::sign::{impl yedoma::sign::Shown for seed_engine::relay::Relay}::bits]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.seed_engine.relay.Relay.Insts.YedomaSignShown.bits
  (self : seed_engine.relay.Relay) (p : seed_engine.program.Public) :
  Result (Slice Std.U64)
  := do
  seed_engine.relay.Relay.public_bits self p

/-- Trait implementation: [yedoma::sign::{impl yedoma::sign::Shown for seed_engine::relay::Relay}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.seed_engine.relay.Relay.Insts.YedomaSignShown : sign.Shown
  seed_engine.relay.Relay := {
  bits := seed_engine.relay.Relay.Insts.YedomaSignShown.bits
  residues := seed_engine.relay.Relay.Insts.YedomaSignShown.residues
}

/-- [yedoma::sign::{yedoma::sign::Script}::want]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.want
  (self : sign.Script) (ring : seed_engine.program.Ring) (count1 : Std.Usize)
  (what : sign.Want) :
  Result (seed_engine.program.Wire × sign.Script)
  := do
  let (w, p) ←
    seed_engine.program.Program.given self.program ring count1 self.done 0#u32
  let v ← alloc.vec.Vec.push self.wants (w, what)
  ok (w, { self with program := p, wants := v })

/-- [yedoma::sign::cut]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.cut
  (total : Std.Usize) (i : Std.Usize) (count1 : Std.Usize) :
  Result Std.Usize
  := do
  if i = count1
  then ok total
  else
    let i1 ← total * i
    let i2 ← i1 / count1
    let i3 ← i2 / 8#usize
    i3 * 8#usize

/-- [yedoma::sign::{yedoma::sign::Script}::piece]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.piece
  (self : sign.Script) (i : Std.Usize) (pieces : Std.Usize)
  (approvers : Std.U32) (fixed : Bool) :
  Result (Std.Usize × Std.Usize × Std.Usize × Std.U32)
  := do
  let i1 ← i % self.p.slots
  let (_, i2) ← profile.Profile.top self.p i1
  let count1 ← 4#usize * i2
  let b ← sealed.Profile.sealed self.p
  let approvers1 ← if b
                   then ok self.online
                   else ok approvers
  if pieces > self.p.slots
  then
    let «from» ← sign.cut count1 i pieces
    let i3 ← i + 1#usize
    let i4 ← sign.cut count1 i3 pieces
    let i5 ← i4 - «from»
    let i6 ← self.p.f + 1#usize
    let i7 ← profile.panel self.online i i6
    ok (0#usize, «from», i5, i7)
  else
    if fixed
    then
      if self.p.approval
      then ok (i, 0#usize, count1, self.online)
      else ok (i, 0#usize, count1, approvers1)
    else ok (i, 0#usize, count1, self.online)

/-- [yedoma::sign::{yedoma::sign::Script}::top_piece]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.top_piece
  (self : sign.Script) (a : Std.Usize) (i : Std.Usize) (pieces : Std.Usize)
  (approvers : Std.U32) (fixed : Bool) :
  Result (seed_engine.program.Public × sign.Script)
  := do
  let (slot, «from», count1, senders) ←
    sign.Script.piece self i pieces approvers fixed
  let p ← seed_engine.program.Program.turn_to self.program slot
  let (w, self1) ←
    sign.Script.want { self with program := p } seed_engine.program.Ring.Bit
      count1 (sign.Want.Top a slot «from» count1)
  let f ← seed_engine.program.Form.impl.linear w
  let (p1, p2) ←
    seed_engine.program.Program.open self1.program f senders 0#usize
  ok (p1, { self1 with program := p2 })

/-- [yedoma::sign::{yedoma::sign::Script}::top_pieces]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.top_pieces_loop.body
  (a : Std.Usize) (pieces : Std.Usize) (approvers : Std.U32) (fixed : Bool)
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script)
  (out : alloc.vec.Vec seed_engine.program.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script ×
    (alloc.vec.Vec seed_engine.program.Public)) ((alloc.vec.Vec
    seed_engine.program.Public) × sign.Script))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let (p, self1) ← sign.Script.top_piece self a i pieces approvers fixed
    let out1 ← alloc.vec.Vec.push out p
    ok (cont (iter1, self1, out1))

/-- [yedoma::sign::{yedoma::sign::Script}::top_pieces]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.top_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) (a : Std.Usize)
  (pieces : Std.Usize) (approvers : Std.U32) (fixed : Bool)
  (out : alloc.vec.Vec seed_engine.program.Public) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × sign.Script)
  := do
  loop
    (fun (iter1, self1, out1) => sign.Script.top_pieces_loop.body a pieces
      approvers fixed iter1 self1 out1)
    (iter, self, out)

/-- [yedoma::sign::{yedoma::sign::Script}::top_pieces]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.top_pieces
  (self : sign.Script) (a : Std.Usize) (pieces : Std.Usize)
  (approvers : Std.U32) (fixed : Bool) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × sign.Script)
  := do
  let out := alloc.vec.Vec.with_capacity seed_engine.program.Public pieces
  sign.Script.top_pieces_loop { start := 0#usize, «end» := pieces } self a
    pieces approvers fixed out

/-- [yedoma::sign::{impl core::default::Default for yedoma::sign::Places}::default]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Places.Insts.CoreDefaultDefault.default : Result sign.Places := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.program.Dot
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.program.Wire
  let v2 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.program.Early
  let v3 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.program.Public
  let v4 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default
      seed_engine.program.Public
  ok
    { fetch := v, fetched := v1, early := v2, shift := v3, v := v4, mark := o }

/-- [yedoma::sign::OPEN]
    Source: 'yedoma/src/sign.rs' -/
@[global_simps, irreducible] def _root_.yedoma.sign.OPEN : Std.Usize := 6#usize

/-- [yedoma::sign::{yedoma::sign::Script}::open_top]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.open_top
  (self : sign.Script) (facts : sign.Facts) (approvers : Std.U32)
  (fixed : Bool) :
  Result sign.Script
  := do
  let a := alloc.vec.Vec.len self.tries
  let p ← seed_engine.program.runs.Program.named self.program a sign.OPEN
  let p1 ← seed_engine.program.Program.pack p (self.p.slots > 1#usize)
  let pieces ←
    if self.p.approval && (self.p.slots = 1#usize)
    then ok self.p.t
    else ok self.p.slots
  let (top, self1) ←
    sign.Script.top_pieces { self with program := p1 } a pieces approvers fixed
  let p2 ← seed_engine.program.Program.pack self1.program false
  let i ← rule.TOP_ROWS
  let p3 ← seed_engine.program.runs.Program.tag p2 i
  let p4 ← sign.Places.Insts.CoreDefaultDefault.default
  let p5 ← sign.Places.Insts.CoreDefaultDefault.default
  let p6 ← sign.Places.Insts.CoreDefaultDefault.default
  let a1 := Array.repeat 256#usize 0#u32
  let w1 := Array.repeat 6#usize a1
  let c_tilde := Array.repeat 64#usize 0#u8
  let c := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.Vec.push self1.tries
      ({
         facts,
         top,
         w1,
         c_tilde,
         c,
         parts := (Array.make 3#usize [ p4, p5, p6 ]),
         alive := true
       } : sign.Try)
  ok { self1 with program := p3, tries := v }

/-- [yedoma::sign::{yedoma::sign::Script}::new]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.new_loop.body
  (i : Std.U32) (facts : Slice sign.Facts) (fixed : Bool)
  (iter : core.ops.range.Range Std.Usize) (s : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some a =>
    let f ← Slice.index_usize facts a
    let s1 ← sign.Script.open_top s f i fixed
    ok (cont (iter1, s1))

/-- [yedoma::sign::{yedoma::sign::Script}::new]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (facts : Slice sign.Facts) (fixed : Bool) (s : sign.Script) :
  Result sign.Script
  := do
  loop
    (fun (iter1, s1) => sign.Script.new_loop.body i facts fixed iter1 s1)
    (iter, s)

/-- [yedoma::sign::{yedoma::sign::Script}::new]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.new
  (group : key.Group) (terms : seed_engine.keys.Terms) (request : sign.Request)
  (facts : Slice sign.Facts) (limits : rule.Limits) :
  Result (core.result.Result (sign.Script × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let i ← rule.TOP_FROM_ALL
  let b ← rule.Limits.holds limits i
  let p ←
    seed_engine.program.runs.Program.run terms request.online
      (group.profile.fixed || (¬ b)) (¬ group.profile.flat)
  let i1 := alloc.vec.Vec.len request.gates
  let i2 := Slice.len facts
  let v := alloc.vec.Vec.with_capacity sign.Try i2
  let b1 ← sealed.Profile.sealed group.profile
  let p1 ←
    if b1
    then seed_engine.program.sealed.Program.guard p request.online false
    else ok p
  let i3 := Slice.len facts
  let s ←
    sign.Script.new_loop { start := 0#usize, «end» := i3 } request.approvers
      facts (group.profile.fixed || (¬ b))
      {
        program := p1,
        p := group.profile,
        limits,
        online := request.online,
        mu := request.mu,
        gates := i1,
        done := 0#usize,
        check := none,
        stage := sign.Stage.Top,
        tries := v,
        current := 0#usize,
        begun := 0#usize,
        pieces := (alloc.vec.Vec.new seed_engine.program.Public),
        v := (alloc.vec.Vec.new Std.U32),
        shifts := (alloc.vec.Vec.new Std.I32),
        count := count.Count.Closed,
        wants := (alloc.vec.Vec.new (seed_engine.program.Wire × sign.Want)),
        spend := (alloc.vec.Vec.new Std.Usize),
        spend_gate := false
      }
  let (r, p2) ← seed_engine.program.runs.Program.grow s.program
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok ({ s with program := p2 }, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sign.Script × seed_engine.program.Plan) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [yedoma::sign::put_names]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.put_names_loop.body
  (names : Slice items.Name) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize names i
    let s ← lift (Array.to_slice n.batch)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let n1 ← Slice.index_usize names i
    let i1 ← lift (UScalar.cast .U16 n1.index)
    let a ← lift (core.num.U16.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [yedoma::sign::put_names]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.put_names_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (names : Slice items.Name) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sign.put_names_loop.body names iter1 out1)
    (iter, out)

/-- [yedoma::sign::put_names]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.put_names
  (out : alloc.vec.Vec Std.U8) (names : Slice items.Name) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len names
  sign.put_names_loop { start := 0#usize, «end» := i } out names

/-- [yedoma::sign::{yedoma::sign::Request}::name]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Request.name
  (self : sign.Request) (kid : Array Std.U8 64#usize)
  (setup : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i := alloc.vec.Vec.len self.attempts
  let i1 := alloc.vec.Vec.len self.gates
  let i2 ← i + i1
  let i3 ← 66#usize * i2
  let i4 ← 336#usize + i3
  let b := alloc.vec.Vec.with_capacity Std.U8 i4
  let s ← lift (Array.to_slice kid)
  let b1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b s
  let s1 ← lift (Array.to_slice setup)
  let b2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b1 s1
  let a ← lift (core.num.U32.to_le_bytes self.online)
  let s2 ← lift (Array.to_slice a)
  let b3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b2 s2
  let a1 ← lift (core.num.U32.to_le_bytes self.approvers)
  let s3 ← lift (Array.to_slice a1)
  let b4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b3 s3
  let s4 ← lift (Array.to_slice self.mu)
  let b5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b4 s4
  let s5 ← lift (Array.to_slice self.message)
  let b6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b5 s5
  let b7 := core.option.Option.is_some self.approved
  let i5 ← lift (UScalar.cast_fromBool .U8 b7)
  let i6 := alloc.vec.Vec.len self.attempts
  let i7 ← lift (UScalar.cast .U8 i6)
  let i8 := alloc.vec.Vec.len self.gates
  let i9 ← lift (UScalar.cast .U8 i8)
  let s6 ← lift (Array.to_slice (Array.make 3#usize [ i5, i7, i9 ]))
  let b8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b6 s6
  let a2 := Array.repeat 64#usize 0#u8
  let a3 ← lift (core.option.Option.unwrap_or self.approved a2)
  let s7 ← lift (Array.to_slice a3)
  let b9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b8 s7
  let s8 := alloc.vec.Vec.deref self.attempts
  let b10 ← sign.put_names b9 s8
  let s9 := alloc.vec.Vec.deref self.gates
  let b11 ← sign.put_names b10 s9
  let s10 := alloc.vec.Vec.deref b11
  seed_engine.name.run s10

/-- [yedoma::sign::put_shorts]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.put_shorts_loop.body
  (names : Slice items.Name) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize names i
    let out1 ← pool.put_short out n
    ok (cont (iter1, out1))

/-- [yedoma::sign::put_shorts]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.put_shorts_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (names : Slice items.Name) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sign.put_shorts_loop.body names iter1 out1)
    (iter, out)

/-- [yedoma::sign::put_shorts]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.put_shorts
  (out : alloc.vec.Vec Std.U8) (names : Slice items.Name) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len names
  sign.put_shorts_loop { start := 0#usize, «end» := i } out names

/-- [yedoma::party::START]
    Source: 'yedoma/src/party.rs' -/
@[global_simps, irreducible] def _root_.yedoma.party.START : Std.U8 := 0#u8

/-- [yedoma::sign::{yedoma::sign::Request}::start]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Request.start
  (self : sign.Request) : Result (alloc.vec.Vec Std.U8) := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ party.START ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← lift (core.num.U32.to_le_bytes self.online)
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let a1 ← lift (core.num.U32.to_le_bytes self.approvers)
  let s1 ← lift (Array.to_slice a1)
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1
  let b := core.option.Option.is_some self.approved
  let i ← lift (UScalar.cast_fromBool .U8 b)
  let ret3 ← alloc.vec.Vec.push ret2 i
  let s2 ← lift (Array.to_slice self.mu)
  let ret4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret3 s2
  let s3 ← lift (Array.to_slice self.message)
  let ret5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret4 s3
  let i1 := alloc.vec.Vec.len self.attempts
  let i2 ← lift (UScalar.cast .U8 i1)
  let i3 := alloc.vec.Vec.len self.gates
  let i4 ← lift (UScalar.cast .U8 i3)
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ i2, i4 ]))
  let ret6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret5 s4
  let s5 := alloc.vec.Vec.deref self.attempts
  let ret7 ← sign.put_shorts ret6 s5
  let s6 := alloc.vec.Vec.deref self.gates
  sign.put_shorts ret7 s6

/-- [yedoma::sign::{yedoma::sign::Script}::opened]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.opened_loop.body
  {S : Type} (ShownInst : sign.Shown S)
  (v : alloc.vec.Vec seed_engine.program.Public) (shown : S)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) v i
    let s ← ShownInst.residues shown p
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [yedoma::sign::{yedoma::sign::Script}::opened]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.opened_loop
  {S : Type} (ShownInst : sign.Shown S) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Public) (shown : S)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.Script.opened_loop.body ShownInst v shown iter1
      out1)
    (iter, out)

/-- [yedoma::sign::{yedoma::sign::Script}::opened]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.opened
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script) (shown : S) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := alloc.vec.Vec.len self.pieces
  sign.Script.opened_loop ShownInst { start := 0#usize, «end» := i }
    self.pieces shown (alloc.vec.Vec.new Std.U32)

/-- [yedoma::sign::{yedoma::sign::Script}::spends]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.spends (self : sign.Script) : Result Bool := do
  let b : Bool ←
    match self.stage with
    | sign.Stage.Top => ok false
    | sign.Stage.Fetch _ => ok false
    | sign.Stage.Shift _ => ok false
    | sign.Stage.Mark i => match i.val with
                           | 1 => ok true
                           | _ => ok false
    | sign.Stage.Check i => match i.val with
                            | 1 => ok true
                            | _ => ok false
    | sign.Stage.Low => ok false
    | sign.Stage.Band => ok false
    | sign.Stage.Release => ok false
  let first : Bool ←
    if b
    then
      do
      let b1 ← if self.p.flat
               then ok self.p.fixed
               else ok false
      ok (¬ b1)
    else ok false
  match self.check with
  | none => ok false
  | some check =>
    if first
    then
      let i ← seed_engine.program.runs.Program.verdict self.program check
      let i1 ← self.done + 1#usize
      ok (i = i1)
    else ok false

/-- [yedoma::sign::{yedoma::sign::Script}::seal_low]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.seal_low
  (self : sign.Script) (on : Bool) : Result sign.Script := do
  let b ← sealed.Profile.sealed self.p
  if b
  then
    if self.p.flat
    then
      if self.p.fixed
      then
        let i ← sealed.SEAL_LOW
        let b1 ← rule.Limits.holds self.limits i
        if b1
        then
          let p ← seed_engine.program.sealed.Program.seal self.program on
          ok { self with program := p }
        else ok self
      else ok self
    else ok self
  else ok self

/-- [yedoma::sign::{yedoma::sign::Script}::open_piece]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.open_piece
  (self : sign.Script) (i : Std.Usize) (parts : Slice seed_engine.program.Wire)
  :
  Result sign.Script
  := do
  let i1 ← self.p.f + 1#usize
  let senders ← profile.panel self.online i i1
  let p ← seed_engine.program.Program.turn_to self.program 0#usize
  let i2 := Slice.len parts
  if i2 = 1#usize
  then
    let w ← Slice.index_usize parts 0#usize
    let f ← seed_engine.program.Form.impl.linear w
    let (p1, p2) ← seed_engine.program.Program.open p f senders self.done
    let v ← alloc.vec.Vec.push self.pieces p1
    ok { self with program := p2, pieces := v }
  else
    let i3 := Slice.len parts
    if i3 > 1#usize
    then
      let (p1, p2) ←
        seed_engine.program.Program.open_parts p parts senders self.done
      let v ← alloc.vec.Vec.push self.pieces p1
      ok { self with program := p2, pieces := v }
    else ok { self with program := p }

/-- [yedoma::sign::wanted]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.wanted
  (stage : sign.Stage) (a : Std.Usize) (slot : Std.Usize) («from» : Std.Usize)
  (count1 : Std.Usize) :
  Result sign.Want
  := do
  match stage with
  | sign.Stage.Top => ok (sign.Want.Release a slot «from» count1)
  | sign.Stage.Fetch _ => ok (sign.Want.Release a slot «from» count1)
  | sign.Stage.Shift _ => ok (sign.Want.Release a slot «from» count1)
  | sign.Stage.Mark _ => ok (sign.Want.Release a slot «from» count1)
  | sign.Stage.Check _ => ok (sign.Want.Release a slot «from» count1)
  | sign.Stage.Low => ok (sign.Want.Low a slot «from» count1)
  | sign.Stage.Band => ok (sign.Want.Band «from» count1)
  | sign.Stage.Release => ok (sign.Want.Release a slot «from» count1)

/-- [yedoma::sign::{yedoma::sign::Script}::parts]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.parts_loop.body
  (stage : sign.Stage) (slots : Slice Std.Usize) («from» : Std.Usize)
  (count1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Script) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × sign.Script))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some k =>
    let i ← Slice.index_usize slots k
    let p ← seed_engine.program.Program.turn_to self.program i
    if count1 > 0#usize
    then
      let i1 ← Slice.index_usize slots k
      let what ← sign.wanted stage self.current i1 «from» count1
      let (w, self1) ←
        sign.Script.want { self with program := p }
          seed_engine.program.Ring.Residue count1 what
      let out1 ← alloc.vec.Vec.push out w
      ok (cont (iter1, self1, out1))
    else ok (cont (iter1, { self with program := p }, out))

/-- [yedoma::sign::{yedoma::sign::Script}::parts]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script)
  (stage : sign.Stage) (slots : Slice Std.Usize) («from» : Std.Usize)
  (count1 : Std.Usize) (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × sign.Script)
  := do
  loop
    (fun (iter1, self1, out1) => sign.Script.parts_loop.body stage slots «from»
      count1 iter1 self1 out1)
    (iter, self, out)

/-- [yedoma::sign::{yedoma::sign::Script}::parts]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.parts
  (self : sign.Script) (stage : sign.Stage) (slots : Slice Std.Usize)
  («from» : Std.Usize) (count1 : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × sign.Script)
  := do
  let i := Slice.len slots
  sign.Script.parts_loop { start := 0#usize, «end» := i } self stage slots
    «from» count1 (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Stage> for yedoma::sign::Stage}::eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : sign.Stage) (other : sign.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | sign.Stage.Top => ok true
    | sign.Stage.Fetch __self_0 =>
      match other with
      | sign.Stage.Top => ok true
      | sign.Stage.Fetch __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | sign.Stage.Shift _ => ok true
      | sign.Stage.Mark _ => ok true
      | sign.Stage.Check _ => ok true
      | sign.Stage.Low => ok true
      | sign.Stage.Band => ok true
      | sign.Stage.Release => ok true
    | sign.Stage.Shift __self_0 =>
      match other with
      | sign.Stage.Top => ok true
      | sign.Stage.Fetch _ => ok true
      | sign.Stage.Shift __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | sign.Stage.Mark _ => ok true
      | sign.Stage.Check _ => ok true
      | sign.Stage.Low => ok true
      | sign.Stage.Band => ok true
      | sign.Stage.Release => ok true
    | sign.Stage.Mark __self_0 =>
      match other with
      | sign.Stage.Top => ok true
      | sign.Stage.Fetch _ => ok true
      | sign.Stage.Shift _ => ok true
      | sign.Stage.Mark __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | sign.Stage.Check _ => ok true
      | sign.Stage.Low => ok true
      | sign.Stage.Band => ok true
      | sign.Stage.Release => ok true
    | sign.Stage.Check __self_0 =>
      match other with
      | sign.Stage.Top => ok true
      | sign.Stage.Fetch _ => ok true
      | sign.Stage.Shift _ => ok true
      | sign.Stage.Mark _ => ok true
      | sign.Stage.Check __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | sign.Stage.Low => ok true
      | sign.Stage.Band => ok true
      | sign.Stage.Release => ok true
    | sign.Stage.Low => ok true
    | sign.Stage.Band => ok true
    | sign.Stage.Release => ok true
  else ok false

/-- [yedoma::sign::{yedoma::sign::Facts}::slots]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Facts.slots
  (self : sign.Facts) : Result (alloc.vec.Vec Std.Usize) := do
  let a ← Array.index_usize self.long 0#usize
  let b ← Array.index_usize self.long 1#usize
  let low ← if a < b
            then ok a
            else ok b
  let high ← if a < b
             then ok b
             else ok a
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let out ← if low > 0#usize
            then alloc.vec.Vec.push ret low
            else ok ret
  if high > low
  then alloc.vec.Vec.push out high
  else ok out

/-- [yedoma::sign::{yedoma::sign::Script}::open]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.open_loop.body
  (stage : sign.Stage) (total : Std.Usize) (t : Std.Usize)
  (slots : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let «from» ← sign.cut total i t
    let s := alloc.vec.Vec.deref slots
    let i1 ← i + 1#usize
    let i2 ← sign.cut total i1 t
    let i3 ← i2 - «from»
    let (parts, self1) ← sign.Script.parts self stage s «from» i3
    let s1 := alloc.vec.Vec.deref parts
    let self2 ← sign.Script.open_piece self1 i s1
    ok (cont (iter1, self2))

/-- [yedoma::sign::{yedoma::sign::Script}::open]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script)
  (stage : sign.Stage) (total : Std.Usize) (t : Std.Usize)
  (slots : alloc.vec.Vec Std.Usize) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.open_loop.body stage total t slots iter1
      self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::open]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.open
  (self : sign.Script) (stage : sign.Stage) (total : Std.Usize) :
  Result sign.Script
  := do
  let b ← sign.Stage.Insts.CoreCmpPartialEqStage.eq stage sign.Stage.Band
  let slots ←
    if b
    then
      do
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array
          Std.Usize 1#usize))
      ok (alloc.slice.Slice.into_vec y)
    else
      do
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
          self.tries self.current
      sign.Facts.slots t.facts
  let p ←
    seed_engine.program.runs.Program.named self.program self.current sign.OPEN
  let v ← alloc.vec.Vec.clear Global self.pieces
  let self1 ←
    sign.Script.open_loop { start := 0#usize, «end» := self.p.t }
      { self with program := p, pieces := v } stage total self.p.t slots
  let p1 ← seed_engine.program.runs.Program.tag self1.program 0#u64
  ok { self1 with program := p1, stage }

/-- [yedoma::sign::{yedoma::sign::Script}::waits]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.waits (self : sign.Script) : Result Bool := do
  match self.check with
  | none => ok false
  | some check =>
    let i ← seed_engine.program.runs.Program.verdict self.program check
    ok (self.done < i)

/-- [yedoma::sign::FETCH]
    Source: 'yedoma/src/sign.rs' -/
@[global_simps, irreducible] def _root_.yedoma.sign.FETCH : Std.Usize := 0#usize

/-- [yedoma::sign::{yedoma::sign::Script}::keep_late]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.keep_late_loop.body
  (i : Std.Usize) (a : Std.Usize) (part : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (v : alloc.vec.Vec sign.Try) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec sign.Try))
    (seed_engine.program.Program × (alloc.vec.Vec sign.Try)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, v))
  | some s =>
    let p1 ← seed_engine.program.Program.turn_to p s
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try) v a
    let p2 ← Array.index_usize t.parts part
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Early) p2.early s
    let (y, p3) ← seed_engine.program.runs.Program.late p1 e i
    let (t1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
        v a
    let (p4, index_mut_back1) ← Array.index_mut_usize t1.parts part
    let v1 ← alloc.vec.Vec.push p4.fetched y
    let a1 := index_mut_back1 { p4 with fetched := v1 }
    let v2 := index_mut_back { t1 with parts := a1 }
    ok (cont (iter1, p3, v2))

/-- [yedoma::sign::{yedoma::sign::Script}::keep_late]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.keep_late_loop
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (i : Std.Usize) (v : alloc.vec.Vec sign.Try) (a : Std.Usize)
  (part : Std.Usize) :
  Result (seed_engine.program.Program × (alloc.vec.Vec sign.Try))
  := do
  loop
    (fun (iter1, p1, v1) => sign.Script.keep_late_loop.body i a part iter1 p1
      v1)
    (iter, p, v)

/-- [yedoma::sign::{yedoma::sign::Script}::keep_late]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.keep_late
  (self : sign.Script) (a : Std.Usize) (part : Std.Usize) :
  Result sign.Script
  := do
  let i ← sign.FETCH + part
  let p ← seed_engine.program.runs.Program.named self.program a i
  let (p1, v) ←
    sign.Script.keep_late_loop { start := 0#usize, «end» := self.p.slots } p
      self.done self.tries a part
  ok { self with program := p1, tries := v }

/-- [yedoma::sign::{yedoma::sign::Script}::living]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.living_loop.body
  (v : alloc.vec.Vec sign.Try) (side : Std.Usize)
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
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try) v a
    let out1 ← if t.alive
               then alloc.vec.Vec.push out (a, side)
               else ok out
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try) v a
    if t1.alive
    then
      if side = 1#usize
      then
        let out2 ← alloc.vec.Vec.push out1 (a, 2#usize)
        ok (cont (iter1, out2))
      else ok (cont (iter1, out1))
    else ok (cont (iter1, out1))

/-- [yedoma::sign::{yedoma::sign::Script}::living]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.living_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Try)
  (side : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sign.Script.living_loop.body v side iter1 out1)
    (iter, out)

/-- [yedoma::sign::{yedoma::sign::Script}::living]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.living
  (self : sign.Script) (side : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.tries
  sign.Script.living_loop { start := 0#usize, «end» := i } self.tries side
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [yedoma::sign::{yedoma::sign::Script}::late]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.late_loop.body
  (all : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all i
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all i
    let self1 ← sign.Script.keep_late self i1 i2
    ok (cont (iter1, self1))

/-- [yedoma::sign::{yedoma::sign::Script}::late]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.late_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.late_loop.body all iter1 self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::late]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.late
  (self : sign.Script) (side : Std.Usize) : Result sign.Script := do
  let all ← sign.Script.living self side
  let p ←
    seed_engine.program.Program.pack self.program (self.p.slots > 1#usize)
  let i := alloc.vec.Vec.len all
  let self1 ←
    sign.Script.late_loop { start := 0#usize, «end» := i }
      { self with program := p } all
  let p1 ← seed_engine.program.Program.pack self1.program false
  let i1 ← rule.FETCH_ROWS
  let p2 ← seed_engine.program.runs.Program.tag p1 i1
  ok { self1 with program := p2 }

/-- [yedoma::sign::{yedoma::sign::Script}::single]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.single (self : sign.Script) : Result Bool := do
  let i := alloc.vec.Vec.len self.tries
  ok (i = 1#usize)

/-- [yedoma::sign::in_doubt]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.in_doubt (count1 : count.Count) : Result (Option Std.Usize) := do
  match count1 with
  | count.Count.Closed => ok none
  | count.Count.Decided => ok none
  | count.Count.Band _ doubt => let i := alloc.vec.Vec.len doubt
                                ok (some i)

/-- [yedoma::sign::NONCE]
    Source: 'yedoma/src/sign.rs' -/
@[global_simps, irreducible] def _root_.yedoma.sign.NONCE : Std.Usize := 1280#usize

/-- [yedoma::sign::{yedoma::sign::Script}::after]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.after
  (self : sign.Script) (number : Std.Usize) : Result sign.Script := do
  let b ← sign.Script.waits { self with stage := (sign.Stage.Check number) }
  if b
  then ok { self with stage := (sign.Stage.Check number) }
  else
    if number = 1#usize
    then
      let self1 ←
        sign.Script.seal_low
          { self with stage := (sign.Stage.Check number), spend_gate := true }
          true
      let self2 ← sign.Script.open self1 sign.Stage.Low profile.LOW
      let self3 ← sign.Script.seal_low self2 false
      if self3.p.flat
      then
        let b1 ← sign.Script.single self3
        if b1
        then sign.Script.late self3 1#usize
        else ok self3
      else ok self3
    else
      let o ← sign.in_doubt self.count
      match o with
      | none =>
        sign.Script.open { self with stage := (sign.Stage.Check number) }
          sign.Stage.Release sign.NONCE
      | some doubt =>
        match number.val with
        | 2 =>
          sign.Script.open { self with stage := (sign.Stage.Check 2#usize) }
            sign.Stage.Band doubt
        | _ =>
          sign.Script.open { self with stage := (sign.Stage.Check number) }
            sign.Stage.Release sign.NONCE

/-- [yedoma::sign::CHECK]
    Source: 'yedoma/src/sign.rs' -/
@[global_simps, irreducible] def _root_.yedoma.sign.CHECK : Std.Usize := 3#usize

/-- [yedoma::sign::{yedoma::sign::Script}::check]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.impl.check
  (self : sign.Script) (number : Std.Usize) : Result sign.Script := do
  let i ← sign.CHECK + number
  let i1 ← i - 1#usize
  let p ← seed_engine.program.runs.Program.named self.program self.current i1
  let (c, p1) ← seed_engine.program.runs.Program.check p self.done
  let a ← rule.CHECKS
  let i2 ← number - 1#usize
  let i3 ← Array.index_usize a i2
  let p2 ← seed_engine.program.runs.Program.tag p1 i3
  ok { self with program := p2, check := (some c) }

/-- [yedoma::sign::{yedoma::sign::Script}::begin]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.begin (self : sign.Script) : Result (Bool × sign.Script) := do
  let all ← sign.Script.living self 0#usize
  let b ← alloc.vec.Vec.is_empty Global all
  if b
  then ok (false, self)
  else
    if self.begun = self.gates
    then
      let i ← rule.NEXT_GATE
      let b1 ← rule.Limits.holds self.limits i
      if b1
      then ok (false, self)
      else
        let (i1, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Std.Usize)) all 0#usize
        let i2 ← self.begun + 1#usize
        let self1 ←
          sign.Script.impl.check { self with current := i1, begun := i2 }
            1#usize
        ok (true, self1)
    else
      let (i, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize)) all 0#usize
      let i1 ← self.begun + 1#usize
      let self1 ←
        sign.Script.impl.check { self with current := i, begun := i1 } 1#usize
      ok (true, self1)

/-- [yedoma::sign::{yedoma::sign::Script}::pass_on]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.pass_on
  (self : sign.Script) : Result (Bool × sign.Script) := do
  let (t, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries self.current
  let v := index_mut_back { t with alive := false }
  let (more, self1) ← sign.Script.begin { self with tries := v }
  if more
  then let self2 ← sign.Script.after self1 1#usize
       ok (true, self2)
  else ok (false, self1)

/-- [yedoma::sign::{yedoma::sign::Script}::counted]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.counted
  (self : sign.Script) (goes : Bool) (number : Std.Usize) :
  Result (Bool × sign.Script)
  := do
  if goes
  then
    let self1 ← sign.Script.impl.check self number
    let self2 ← sign.Script.after self1 number
    ok (true, self2)
  else sign.Script.pass_on self

/-- [yedoma::sign::plain]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.plain
  (wire : seed_engine.program.Wire) (row : Std.Usize) :
  Result seed_engine.program.View
  := do
  let i ← lift (UScalar.hcast .Isize row)
  ok { wire, start := 0#isize, row := i, step := 1#isize }

/-- [yedoma::sign::{yedoma::sign::Script}::shift_in]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.shift_in
  (self : sign.Script) (a : Std.Usize) (part : Std.Usize) (s : Std.Usize) :
  Result sign.Script
  := do
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries a
  let p ← Array.index_usize t.parts part
  let fetch ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Dot) p.fetch s
  let p1 ← seed_engine.program.Program.turn_to self.program s
  let i ← fetch.rows * fetch.cols
  let (w, self1) ←
    sign.Script.want { self with program := p1 } seed_engine.program.Ring.Short
      i (sign.Want.Outer a part s)
  let left ← sign.plain w 0#usize
  let (zeta, self2) ←
    sign.Script.want self1 seed_engine.program.Ring.Short fetch.cols
      (sign.Want.Masks a part s)
  if self2.p.flat
  then
    let i1 ← self2.done + 1#usize
    let ((early, v), p2) ←
      seed_engine.program.runs.Program.early self2.program left fetch zeta i1
    let (t1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
        self2.tries a
    let (p3, index_mut_back1) ← Array.index_mut_usize t1.parts part
    let v1 ← alloc.vec.Vec.push p3.early early
    let a1 := index_mut_back1 { p3 with early := v1 }
    let v2 := index_mut_back { t1 with parts := a1 }
    let (t2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
        v2 a
    let (p4, index_mut_back3) ← Array.index_mut_usize t2.parts part
    let v3 ← alloc.vec.Vec.push p4.shift v
    let a2 := index_mut_back3 { p4 with shift := v3 }
    let v4 := index_mut_back2 { t2 with parts := a2 }
    ok { self2 with program := p2, tries := v4 }
  else
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        self2.tries a
    let p2 ← Array.index_usize t1.parts part
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) p2.fetched s
    let right ← sign.plain w1 0#usize
    let (v, p3) ←
      seed_engine.program.Program.open_dot self2.program
        {
          left,
          right,
          outer := fetch.cols,
          rows := 1#usize,
          cols := 1#usize,
          inner := fetch.rows
        } (some zeta) self2.online self2.done
    let (t2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
        self2.tries a
    let (p4, index_mut_back1) ← Array.index_mut_usize t2.parts part
    let v1 ← alloc.vec.Vec.push p4.shift v
    let a1 := index_mut_back1 { p4 with shift := v1 }
    let v2 := index_mut_back { t2 with parts := a1 }
    ok { self2 with program := p3, tries := v2 }

/-- [yedoma::sign::PARTS]
    Source: 'yedoma/src/sign.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.sign.PARTS : Array profile.Kind 3#usize :=
  Array.make 3#usize [
    profile.Kind.Low, profile.Kind.Kept, profile.Kind.Fresh
    ]

/-- [yedoma::sign::{yedoma::sign::Facts}::held_in]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Facts.held_in_loop.body
  (self : sign.Facts) (p : profile.Profile) (part : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize self.index part
    let i1 ← profile.Profile.short_slot p i j
    if i1 = s
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [yedoma::sign::{yedoma::sign::Facts}::held_in]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Facts.held_in_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Facts)
  (p : profile.Profile) (part : Std.Usize) (s : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => sign.Facts.held_in_loop.body self p part s iter1
      out1)
    (iter, out)

/-- [yedoma::sign::{yedoma::sign::Facts}::held_in]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Facts.held_in
  (self : sign.Facts) (p : profile.Profile) (part : Std.Usize) (s : Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let k ← Array.index_usize sign.PARTS part
  let s1 ← profile.Kind.shape k
  sign.Facts.held_in_loop { start := 0#usize, «end» := s1.slots } self p part s
    (alloc.vec.Vec.new Std.Usize)

/-- [yedoma::sign::{yedoma::sign::Script}::fetch_in]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.fetch_in
  (self : sign.Script) (a : Std.Usize) (part : Std.Usize) (s : Std.Usize)
  (keep : Bool) :
  Result sign.Script
  := do
  let k ← Array.index_usize sign.PARTS part
  let shape ← profile.Kind.shape k
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries a
  let v ← sign.Facts.held_in t.facts self.p part s
  let cols := alloc.vec.Vec.len v
  let rows ← profile.Shape.rows shape
  let inner ← 1#usize <<< shape.inner
  let p ← seed_engine.program.Program.turn_to self.program s
  let (e, self1) ←
    sign.Script.want { self with program := p } seed_engine.program.Ring.Short
      shape.places (sign.Want.Shifts a part s)
  let i ← cols * inner
  let (b, self2) ←
    sign.Script.want self1 seed_engine.program.Ring.Short i (sign.Want.Inner a
      part s)
  let v1 ← sign.plain e inner
  let v2 ← sign.plain b inner
  let (t1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self2.tries a
  let (p1, index_mut_back1) ← Array.index_mut_usize t1.parts part
  let v3 ←
    alloc.vec.Vec.push p1.fetch
      ({ left := v1, right := v2, outer := 1#usize, rows, cols, inner } :
      seed_engine.program.Dot)
  if keep
  then
    let (y, p2) ←
      seed_engine.program.Program.keep_dot self2.program
        { left := v1, right := v2, outer := 1#usize, rows, cols, inner }
        self2.online self2.done
    let a1 := index_mut_back1 { p1 with fetch := v3 }
    let v4 := index_mut_back { t1 with parts := a1 }
    let (t2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
        v4 a
    let (p3, index_mut_back3) ← Array.index_mut_usize t2.parts part
    let v5 ← alloc.vec.Vec.push p3.fetched y
    let a2 := index_mut_back3 { p3 with fetched := v5 }
    let v6 := index_mut_back2 { t2 with parts := a2 }
    ok { self2 with program := p2, tries := v6 }
  else
    let a1 := index_mut_back1 { p1 with fetch := v3 }
    let v4 := index_mut_back { t1 with parts := a1 }
    ok { self2 with tries := v4 }

/-- [yedoma::sign::{yedoma::sign::Script}::fetch]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.fetch_loop.body
  (a : Std.Usize) (part : Std.Usize) (keep : Bool)
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let self1 ← sign.Script.fetch_in self a part s keep
    ok (cont (iter1, self1))

/-- [yedoma::sign::{yedoma::sign::Script}::fetch]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.fetch_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) (a : Std.Usize)
  (part : Std.Usize) (keep : Bool) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.fetch_loop.body a part keep iter1 self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::fetch]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.fetch
  (self : sign.Script) (a : Std.Usize) (part : Std.Usize) (keep : Bool) :
  Result sign.Script
  := do
  let i ← sign.FETCH + part
  let p ← seed_engine.program.runs.Program.named self.program a i
  let self1 ←
    sign.Script.fetch_loop { start := 0#usize, «end» := self.p.slots }
      { self with program := p } a part keep
  let i1 ← rule.FETCH_ROWS
  let p1 ← seed_engine.program.runs.Program.tag self1.program i1
  ok { self1 with program := p1 }

/-- [yedoma::sign::{yedoma::sign::Script}::shift]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.shift_loop.body
  (a : Std.Usize) (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let self1 ← sign.Script.shift_in self a part s
    ok (cont (iter1, self1))

/-- [yedoma::sign::{yedoma::sign::Script}::shift]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.shift_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) (a : Std.Usize)
  (part : Std.Usize) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.shift_loop.body a part iter1 self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::shift]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.shift
  (self : sign.Script) (a : Std.Usize) (part : Std.Usize) :
  Result sign.Script
  := do
  let self1 ←
    if self.p.flat
    then sign.Script.fetch self a part false
    else ok self
  let p ← seed_engine.program.runs.Program.named self1.program a sign.OPEN
  let self2 ←
    sign.Script.shift_loop { start := 0#usize, «end» := self1.p.slots }
      { self1 with program := p } a part
  let i ← rule.SHIFT_ROWS
  let p1 ← seed_engine.program.runs.Program.tag self2.program i
  ok { self2 with program := p1 }

/-- [yedoma::sign::{yedoma::sign::Script}::enter]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.enter_loop.body
  (all : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (a, part) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all i
    let self1 ←
      if part = 1#usize
      then
        do
        let v ← alloc.vec.Vec.push self.spend a
        ok { self with spend := v }
      else ok self
    if self1.p.flat
    then let self2 ← sign.Script.shift self1 a part
         ok (cont (iter1, self2))
    else
      let self2 ← sign.Script.fetch self1 a part true
      ok (cont (iter1, self2))

/-- [yedoma::sign::{yedoma::sign::Script}::enter]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.enter_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.enter_loop.body all iter1 self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::enter]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.enter
  (self : sign.Script) (side : Std.Usize) : Result sign.Script := do
  let all ← sign.Script.living self side
  let i := alloc.vec.Vec.len all
  let self1 ← sign.Script.enter_loop { start := 0#usize, «end» := i } self all
  let self2 ←
    if self1.p.flat
    then if side = 1#usize
         then sign.Script.late self1 0#usize
         else ok self1
    else ok self1
  if self2.p.flat
  then ok { self2 with stage := (sign.Stage.Shift side) }
  else ok { self2 with stage := (sign.Stage.Fetch side) }

/-- [yedoma::sign::{yedoma::sign::Try}::clear]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Try.clear
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Try) (part : Std.Usize)
  (shown : S) :
  Result Bool
  := do
  let p ← Array.index_usize self.parts part
  match p.mark with
  | none => ok true
  | some mark =>
    let s ← ShownInst.bits shown mark
    let i ← Slice.index_usize s 0#usize
    ok (i = 0#u64)

/-- [yedoma::sign::{yedoma::sign::Script}::filter]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.filter_loop.body
  {S : Type} (ShownInst : sign.Shown S) (shown : S)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (a, part) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        self.tries a
    let clear ← sign.Try.clear ShownInst t part shown
    let (t1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
        self.tries a
    let v := index_mut_back { t1 with alive := (t1.alive && clear) }
    ok (cont (iter1, { self with tries := v }))

/-- [yedoma::sign::{yedoma::sign::Script}::filter]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.filter_loop
  {S : Type} (ShownInst : sign.Shown S) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Script) (shown : S)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.filter_loop.body ShownInst shown all
      iter1 self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::filter]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.filter
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script) (side : Std.Usize)
  (shown : S) :
  Result (Bool × sign.Script)
  := do
  let all ← sign.Script.living self side
  let i := alloc.vec.Vec.len all
  let self1 ←
    sign.Script.filter_loop ShownInst { start := 0#usize, «end» := i } self
      shown all
  let v ← sign.Script.living self1 0#usize
  let b ← alloc.vec.Vec.is_empty Global v
  ok (¬ b, self1)

/-- [yedoma::sign::{yedoma::sign::Script}::marked]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.marked
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script) (side : Std.Usize)
  (shown : S) :
  Result (Bool × sign.Script)
  := do
  let i ← lift (UScalar.cast_fromBool .Usize (side > 0#usize))
  let (b, self1) ← sign.Script.filter ShownInst self i shown
  if b
  then
    if side = 0#usize
    then let self2 ← sign.Script.enter self1 1#usize
         ok (true, self2)
    else
      let b1 ← sign.Script.single self1
      if b1
      then let self2 ← sign.Script.after self1 1#usize
           ok (true, self2)
      else
        let (b2, self2) ← sign.Script.begin self1
        if b2
        then let self3 ← sign.Script.after self2 1#usize
             ok (true, self3)
        else ok (false, self2)
  else ok (false, self1)

/-- [yedoma::sign::put_held]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.put_held_loop.body
  (held : Slice Std.Usize) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← Slice.index_usize held i
    let s ← Slice.update v i2 i1
    ok (cont (iter1, s))

/-- [yedoma::sign::put_held]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.put_held_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (held : Slice Std.Usize) (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, v1) => sign.put_held_loop.body held values iter1 v1)
    (iter, v)

/-- [yedoma::sign::put_held]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.put_held
  (v : Slice Std.U32) (held : Slice Std.Usize) (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len held
  sign.put_held_loop { start := 0#usize, «end» := i } v held values

/-- [yedoma::sign::shifted]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.shifted_loop.body
  {S : Type} (ShownInst : sign.Shown S) (p : profile.Profile)
  (facts : sign.Facts) (part : Std.Usize)
  (shift : Slice seed_engine.program.Public) (shown : S)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let v1 ← sign.Facts.held_in facts p part s
    let s2 := alloc.vec.Vec.deref v1
    let p1 ← Slice.index_usize shift s
    let s3 ← ShownInst.residues shown p1
    let s4 ← sign.put_held s1 s2 s3
    let v2 := deref_mut_back s4
    ok (cont (iter1, v2))

/-- [yedoma::sign::shifted]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.shifted_loop
  {S : Type} (ShownInst : sign.Shown S) (iter : core.ops.range.Range Std.Usize)
  (p : profile.Profile) (facts : sign.Facts) (part : Std.Usize)
  (shift : Slice seed_engine.program.Public) (shown : S)
  (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => sign.shifted_loop.body ShownInst p facts part shift
      shown iter1 v1)
    (iter, v)

/-- [yedoma::sign::shifted]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.shifted
  {S : Type} (ShownInst : sign.Shown S) (p : profile.Profile)
  (facts : sign.Facts) (part : Std.Usize)
  (shift : Slice seed_engine.program.Public) (shown : S) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let k ← Array.index_usize sign.PARTS part
  let s ← profile.Kind.shape k
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 s.slots
  let i := Slice.len shift
  sign.shifted_loop ShownInst { start := 0#usize, «end» := i } p facts part
    shift shown v

/-- [yedoma::sign::{yedoma::sign::Script}::mark]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.mark
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script) (a : Std.Usize)
  (part : Std.Usize) (shown : S) :
  Result sign.Script
  := do
  let k ← Array.index_usize sign.PARTS part
  let s ← profile.Kind.shape k
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries a
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries a
  let p ← Array.index_usize t1.parts part
  let s1 := alloc.vec.Vec.deref p.shift
  let v ← sign.shifted ShownInst self.p t.facts part s1 shown
  let (t2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries a
  massert (part < 3#usize)
  let (p1, index_mut_back1) ← Array.index_mut_usize t2.parts part
  let a1 := index_mut_back1 p1
  let (p2, index_mut_back2) ← Array.index_mut_usize a1 part
  let p3 ← seed_engine.program.runs.Program.named self.program a sign.OPEN
  let i ← Array.index_usize t.facts.bits part
  let p4 ← seed_engine.program.Program.turn_to p3 i
  let a2 := index_mut_back2 { p2 with v }
  let v1 := index_mut_back { t2 with parts := a2 }
  let i1 ← 3#usize * s.slots
  let (w, self1) ←
    sign.Script.want { self with program := p4, tries := v1 }
      seed_engine.program.Ring.Bit i1 (sign.Want.Mark a part 0#usize)
  let left ← sign.plain w 0#usize
  let i2 ← 3#usize * s.slots
  let (w1, self2) ←
    sign.Script.want self1 seed_engine.program.Ring.Bit i2 (sign.Want.Mark a
      part 1#usize)
  let right ← sign.plain w1 0#usize
  let (linear, self3) ←
    sign.Script.want self2 seed_engine.program.Ring.Bit s.slots (sign.Want.Mark
      a part 2#usize)
  let (mark, p5) ←
    seed_engine.program.Program.open_dot self3.program
      {
        left,
        right,
        outer := s.slots,
        rows := 1#usize,
        cols := 1#usize,
        inner := 3#usize
      } (some linear) self3.online self3.done
  let (t3, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self3.tries a
  let (p6, index_mut_back4) ← Array.index_mut_usize t3.parts part
  let i3 ← rule.MARK_ROWS
  let p7 ← seed_engine.program.runs.Program.tag p5 i3
  let a3 := index_mut_back4 { p6 with mark := (some mark) }
  let v2 := index_mut_back3 { t3 with parts := a3 }
  ok { self3 with program := p7, tries := v2 }

/-- [yedoma::sign::{yedoma::sign::Script}::mark_all]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.mark_all_loop.body
  {S : Type} (ShownInst : sign.Shown S) (all : Slice (Std.Usize × Std.Usize))
  (shown : S) (iter : core.ops.range.Range Std.Usize) (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (i1, _) ← Slice.index_usize all i
    let (_, i2) ← Slice.index_usize all i
    let self1 ← sign.Script.mark ShownInst self i1 i2 shown
    ok (cont (iter1, self1))

/-- [yedoma::sign::{yedoma::sign::Script}::mark_all]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.mark_all_loop
  {S : Type} (ShownInst : sign.Shown S) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Script) (all : Slice (Std.Usize × Std.Usize)) (shown : S) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.mark_all_loop.body ShownInst all shown
      iter1 self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::mark_all]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.mark_all
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script)
  (all : Slice (Std.Usize × Std.Usize)) (shown : S) :
  Result sign.Script
  := do
  let i := Slice.len all
  sign.Script.mark_all_loop ShownInst { start := 0#usize, «end» := i } self all
    shown

/-- [yedoma::sign::{yedoma::sign::Script}::marks]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.marks
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script) (side : Std.Usize)
  (shown : S) :
  Result (Bool × sign.Script)
  := do
  let single ← sign.Script.single self
  let all ← sign.Script.living self side
  let beside ← if side = 1#usize
               then ok single
               else ok false
  if beside
  then
    if self.p.flat
    then
      let (b, self1) ← sign.Script.begin self
      if b
      then
        let s := alloc.vec.Vec.deref all
        let self2 ← sign.Script.mark_all ShownInst self1 s shown
        if side = 1#usize
        then
          if single
          then ok (true, { self2 with stage := (sign.Stage.Mark side) })
          else
            let self3 ← sign.Script.late self2 1#usize
            ok (true, { self3 with stage := (sign.Stage.Mark side) })
        else ok (true, { self2 with stage := (sign.Stage.Mark side) })
      else ok (false, self1)
    else
      let s := alloc.vec.Vec.deref all
      let self1 ← sign.Script.mark_all ShownInst self s shown
      let (b, self2) ← sign.Script.begin self1
      if b
      then
        if side = 1#usize
        then ok (true, { self2 with stage := (sign.Stage.Mark side) })
        else ok (true, { self2 with stage := (sign.Stage.Mark side) })
      else ok (false, self2)
  else
    let s := alloc.vec.Vec.deref all
    let self1 ← sign.Script.mark_all ShownInst self s shown
    if side = 1#usize
    then
      if self.p.flat
      then
        if single
        then ok (true, { self1 with stage := (sign.Stage.Mark side) })
        else
          let self2 ← sign.Script.late self1 1#usize
          ok (true, { self2 with stage := (sign.Stage.Mark side) })
      else ok (true, { self1 with stage := (sign.Stage.Mark side) })
    else ok (true, { self1 with stage := (sign.Stage.Mark side) })

/-- [yedoma::sign::{yedoma::sign::Script}::shifts]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.impl.shifts_loop.body
  (all : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Script)
    sign.Script)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all i
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) all i
    let self1 ← sign.Script.shift self i1 i2
    ok (cont (iter1, self1))

/-- [yedoma::sign::{yedoma::sign::Script}::shifts]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.impl.shifts_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Script)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result sign.Script
  := do
  loop
    (fun (iter1, self1) => sign.Script.impl.shifts_loop.body all iter1 self1)
    (iter, self)

/-- [yedoma::sign::{yedoma::sign::Script}::shifts]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.impl.shifts
  (self : sign.Script) (side : Std.Usize) : Result sign.Script := do
  let all ← sign.Script.living self side
  let i := alloc.vec.Vec.len all
  let self1 ←
    sign.Script.impl.shifts_loop { start := 0#usize, «end» := i } self all
  ok { self1 with stage := (sign.Stage.Shift side) }

/-- [yedoma::sign::{yedoma::sign::Script}::band]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.band
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script) (shown : S) :
  Result Bool
  := do
  match self.count with
  | count.Count.Closed => ok false
  | count.Count.Decided => ok false
  | count.Count.Band sure doubt =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U32)
        self.v ()
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.I32)
        self.shifts ()
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
        self.tries self.current
    let s2 ← lift (Array.to_slice t.w1)
    let s3 ← core.slice.SliceArray.as_flattened s2
    let s4 := alloc.vec.Vec.deref doubt
    let v ← sign.Script.opened ShownInst self shown
    let s5 := alloc.vec.Vec.deref v
    let i ← profile.Profile.gate_range self.p
    count.band (s, s1, s3) (sure, s4) s5 i self.limits.hints

/-- [yedoma::sign::hint_shifts]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.hint_shifts_loop.body
  (group : key.Group) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize group.t i
    let (_, t0) ← mldsa.round.power2rounds a
    let a1 ← mldsa.ring.challenge_times c t0
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI32 out s
    ok (cont (iter1, out1))

/-- [yedoma::sign::hint_shifts]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.hint_shifts_loop
  (iter : core.ops.range.Range Std.Usize) (group : key.Group)
  (c : Array Std.U32 256#usize) (out : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, out1) => sign.hint_shifts_loop.body group c iter1 out1)
    (iter, out)

/-- [yedoma::sign::hint_shifts]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.hint_shifts
  (group : key.Group) (c : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.I32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I32 profile.LOW
  sign.hint_shifts_loop { start := 0#usize, «end» := 6#usize } group c out

/-- [yedoma::sign::{yedoma::sign::Script}::count]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.impl.count
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script)
  (group : key.Group) (shown : S) :
  Result sign.Script
  := do
  let v ← sign.Script.opened ShownInst self shown
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries self.current
  let v1 ← sign.hint_shifts group t.c
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
      self.tries self.current
  let s ← lift (Array.to_slice t1.w1)
  let w1 ← core.slice.SliceArray.as_flattened s
  let range ← profile.Profile.gate_range self.p
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref v1
  let c ← count.count s1 s2 w1 range self.limits.hints
  ok { self with v, shifts := v1, count := c }

/-- [yedoma::sign::put_lanes]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.put_lanes_loop.body
  (bits : Slice Std.U64) (lane : Std.Usize) (first : Std.Usize)
  (places : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some l =>
    let i ← lane + l
    let i1 ← i % places
    let n ← first + i1
    let i2 ← l / 64#usize
    let i3 ← Slice.index_usize bits i2
    let i4 ← l % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← lane + l
    let i9 ← i8 / places
    let i10 ← i7 <<< i9
    let i11 ← n / 256#usize
    let i12 ← n % 256#usize
    let a ← Array.index_usize w1 i11
    let i13 ← Array.index_usize a i12
    let i14 ← lift (i13 ||| i10)
    let (a1, index_mut_back) ← Array.index_mut_usize w1 i11
    let a2 ← Array.update a1 i12 i14
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [yedoma::sign::put_lanes]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.put_lanes_loop
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) (bits : Slice Std.U64)
  (lane : Std.Usize) (first : Std.Usize) (places : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, w11) => sign.put_lanes_loop.body bits lane first places iter1
      w11)
    (iter, w1)

/-- [yedoma::sign::put_lanes]:
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.put_lanes
  (w1 : Array (Array Std.U32 256#usize) 6#usize) (bits : Slice Std.U64)
  (lane : Std.Usize) (count1 : Std.Usize) (first : Std.Usize)
  (places : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  sign.put_lanes_loop { start := 0#usize, «end» := count1 } w1 bits lane first
    places

/-- [yedoma::sign::read_piece]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.read_piece
  {S : Type} (ShownInst : sign.Shown S) (p : profile.Profile)
  (top : Slice seed_engine.program.Public) (i : Std.Usize) (shown : S)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let i1 := Slice.len top
  let pieces ← i1 / p.slots
  let i2 ← i % p.slots
  let (first, places) ← profile.Profile.top p i2
  let i3 ← 4#usize * places
  let i4 ← i % pieces
  let «from» ← sign.cut i3 i4 pieces
  let i5 ← 4#usize * places
  let i6 ← i % pieces
  let i7 ← i6 + 1#usize
  let «to» ← sign.cut i5 i7 pieces
  let p1 ← Slice.index_usize top i
  let s ← ShownInst.bits shown p1
  let i8 ← «to» - «from»
  sign.put_lanes w1 s «from» i8 first places

/-- [yedoma::sign::read_top]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.read_top_loop.body
  {S : Type} (ShownInst : sign.Shown S) (p : profile.Profile)
  (top : Slice seed_engine.program.Public) (shown : S)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some i =>
    let w11 ← sign.read_piece ShownInst p top i shown w1
    ok (cont (iter1, w11))

/-- [yedoma::sign::read_top]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.read_top_loop
  {S : Type} (ShownInst : sign.Shown S) (iter : core.ops.range.Range Std.Usize)
  (p : profile.Profile) (top : Slice seed_engine.program.Public) (shown : S)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, w11) => sign.read_top_loop.body ShownInst p top shown iter1
      w11)
    (iter, w1)

/-- [yedoma::sign::read_top]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.read_top
  {S : Type} (ShownInst : sign.Shown S) (p : profile.Profile)
  (top : Slice seed_engine.program.Public) (shown : S)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let i := Slice.len top
  sign.read_top_loop ShownInst { start := 0#usize, «end» := i } p top shown w1

/-- [yedoma::sign::{yedoma::sign::Try}::hash]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Try.hash
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Try) (p : profile.Profile)
  (mu : Array Std.U8 64#usize) (shown : S) :
  Result (Bool × sign.Try)
  := do
  let s := alloc.vec.Vec.deref self.top
  let a ← sign.read_top ShownInst p s shown self.w1
  let s1 ← lift (Array.to_slice a)
  let a1 ← mldsa.hash.commitment_hash mldsa.params.Set.MlDsa65 mu s1
  let s2 ← lift (Array.to_slice a1)
  let (c, good) ← mldsa.sample.try_challenge mldsa.params.Set.MlDsa65 s2
  ok (good, { self with w1 := a, c_tilde := a1, c })

/-- [yedoma::sign::{yedoma::sign::Script}::hash]: loop body 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop_body]
def _root_.yedoma.sign.Script.hash_loop.body
  {S : Type} (ShownInst : sign.Shown S) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (shown : S)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sign.Try)
  (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sign.Try) × Bool) ((alloc.vec.Vec sign.Try) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, whole))
  | some a1 =>
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Try)
        v a1
    let (b, t1) ← sign.Try.hash ShownInst t p a shown
    let v1 := index_mut_back t1
    ok (cont (iter1, v1, whole && b))

/-- [yedoma::sign::{yedoma::sign::Script}::hash]: loop 0:
    Source: 'yedoma/src/sign.rs' -/
@[rust_loop]
def _root_.yedoma.sign.Script.hash_loop
  {S : Type} (ShownInst : sign.Shown S) (iter : core.ops.range.Range Std.Usize)
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec sign.Try) (shown : S) (whole : Bool) :
  Result ((alloc.vec.Vec sign.Try) × Bool)
  := do
  loop
    (fun (iter1, v1, whole1) => sign.Script.hash_loop.body ShownInst p a shown
      iter1 v1 whole1)
    (iter, v, whole)

/-- [yedoma::sign::{yedoma::sign::Script}::hash]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.hash
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script) (shown : S) :
  Result (Bool × sign.Script)
  := do
  let i := alloc.vec.Vec.len self.tries
  let (v, whole) ←
    sign.Script.hash_loop ShownInst { start := 0#usize, «end» := i } 
      self.p self.mu self.tries shown true
  ok (whole, { self with tries := v })

/-- [yedoma::sign::{yedoma::sign::Script}::step]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.step
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script)
  (group : key.Group) (shown : S) :
  Result (Bool × sign.Script)
  := do
  match self.stage with
  | sign.Stage.Top =>
    let (whole, self1) ← sign.Script.hash ShownInst self shown
    if whole
    then let self2 ← sign.Script.enter self1 0#usize
         ok (true, self2)
    else ok (false, self1)
  | sign.Stage.Fetch side =>
    let self1 ← sign.Script.impl.shifts self side
    ok (true, self1)
  | sign.Stage.Shift side => sign.Script.marks ShownInst self side shown
  | sign.Stage.Mark side => sign.Script.marked ShownInst self side shown
  | sign.Stage.Check number =>
    let self1 ← sign.Script.after self number
    ok (true, self1)
  | sign.Stage.Low =>
    let self1 ← sign.Script.impl.count ShownInst self group shown
    match self1.count with
    | count.Count.Closed => sign.Script.counted self1 (¬ true) 2#usize
    | count.Count.Decided => sign.Script.counted self1 (¬ false) 2#usize
    | count.Count.Band _ _ => sign.Script.counted self1 (¬ false) 2#usize
  | sign.Stage.Band =>
    let goes ← sign.Script.band ShownInst self shown
    sign.Script.counted self goes 3#usize
  | sign.Stage.Release => ok (false, self)

/-- [yedoma::sign::{yedoma::sign::Script}::next]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.next
  {S : Type} (ShownInst : sign.Shown S) (self : sign.Script)
  (group : key.Group) (shown : S) :
  Result ((core.result.Result sign.Flow seed_engine.Abort) × sign.Script)
  := do
  let i ← self.done + 1#usize
  let v ← alloc.vec.Vec.clear Global self.wants
  let v1 ← alloc.vec.Vec.clear Global self.spend
  let b ←
    sign.Stage.Insts.CoreCmpPartialEqStage.eq self.stage sign.Stage.Release
  if b
  then
    ok (core.result.Result.Ok sign.Flow.Released,
      { self with done := i, wants := v, spend := v1, spend_gate := false })
  else
    let (b1, self1) ←
      sign.Script.step ShownInst
        { self with done := i, wants := v, spend := v1, spend_gate := false }
        group shown
    if b1
    then
      let b2 ← sign.Script.spends self1
      let b3 ← alloc.vec.Vec.is_empty Global self1.wants
      if b3
      then
        let b4 ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            seed_engine.program.Check.Insts.CoreCmpPartialEqCheck self1.check
            self.check
        if b4
        then
          ok (core.result.Result.Ok (sign.Flow.Send none),
            { self1 with spend_gate := (self1.spend_gate || b2) })
        else
          let (r, p) ← seed_engine.program.runs.Program.grow self1.program
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok (sign.Flow.Send (some val)),
              { self1 with program := p, spend_gate := (self1.spend_gate || b2)
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                sign.Flow (core.convert.FromSame seed_engine.Abort) residual
            ok (r1,
              { self1 with program := p, spend_gate := (self1.spend_gate || b2)
              })
      else
        let (r, p) ← seed_engine.program.runs.Program.grow self1.program
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (sign.Flow.Send (some val)),
            { self1 with program := p, spend_gate := (self1.spend_gate || b2) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              sign.Flow (core.convert.FromSame seed_engine.Abort) residual
          ok (r1,
            { self1 with program := p, spend_gate := (self1.spend_gate || b2) })
    else ok (core.result.Result.Ok sign.Flow.Close, self1)

/-- [yedoma::sign::{yedoma::sign::Script}::gate]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Script.gate (self : sign.Script) : Result Std.Usize := do
  let i ← rule.NEXT_GATE
  let b ← rule.Limits.holds self.limits i
  if b
  then self.begun - 1#usize
  else ok 0#usize

/-- [yedoma::party::HEAD]
    Source: 'yedoma/src/party.rs' -/
@[global_simps, irreducible] def _root_.yedoma.party.HEAD : Std.Usize := 140#usize

/-- [yedoma::sign::{yedoma::sign::Head}::of]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Head.of
  (b : Slice Std.U8) :
  Result (core.result.Result sign.Head seed_engine.Abort)
  := do
  let i := Slice.len b
  if i < party.HEAD
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← party.HEAD - 2#usize
    let i2 ← Slice.index_usize b i1
    let count1 ← lift (UScalar.cast .Usize i2)
    let i3 ← party.HEAD - 1#usize
    let i4 ← Slice.index_usize b i3
    let gates1 ← lift (UScalar.cast .Usize i4)
    let i5 ← Slice.index_usize b 9#usize
    let i6 := Slice.len b
    let i7 ← count1 + gates1
    let i8 ← 10#usize * i7
    let i9 ← party.HEAD + i8
    if ((¬ (((0#usize < gates1) && (gates1 <= count1)) && (count1 <=
      profile.MOST_AT_ONCE))) || (i5 > 1#u8)) || (i6 != i9)
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i10 ← Slice.index_usize b 1#usize
      let i11 ← Slice.index_usize b 2#usize
      let i12 ← Slice.index_usize b 3#usize
      let i13 ← Slice.index_usize b 4#usize
      let online ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i10, i11, i12, i13 ]))
      let i14 ← Slice.index_usize b 5#usize
      let i15 ← Slice.index_usize b 6#usize
      let i16 ← Slice.index_usize b 7#usize
      let i17 ← Slice.index_usize b 8#usize
      let approvers ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i14, i15, i16, i17 ]))
      let mu := Array.repeat 64#usize 0#u8
      let message := Array.repeat 64#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut mu)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 10#usize, «end» := 74#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut message)
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 74#usize, «end» := 138#usize }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let mu1 := to_slice_mut_back s2
      let message1 := to_slice_mut_back1 s5
      let i18 ← Slice.index_usize b 9#usize
      ok (core.result.Result.Ok
        {
          request :=
            {
              online,
              approvers,
              mu := mu1,
              message := message1,
              approved := none,
              attempts := (alloc.vec.Vec.new items.Name),
              gates := (alloc.vec.Vec.new items.Name)
            },
          kept := (i18 = 1#u8),
          counts := (count1, gates1)
        })

/-- [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Request}::clone]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Request.Insts.CoreCloneClone.clone
  (self : sign.Request) : Result sign.Request := do
  let i ← lift (core.clone.impls.CloneU32.clone self.online)
  let i1 ← lift (core.clone.impls.CloneU32.clone self.approvers)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.mu
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.message
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      64#usize core.clone.CloneU8) self.approved
  let v ←
    alloc.vec.CloneVec.clone items.Name.Insts.CoreCloneClone self.attempts
  let v1 ← alloc.vec.CloneVec.clone items.Name.Insts.CoreCloneClone self.gates
  ok
    {
      online := i,
      approvers := i1,
      mu := a,
      message := a1,
      approved := o,
      attempts := v,
      gates := v1
    }

/-- Trait implementation: [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Request}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Request.Insts.CoreCloneClone : core.clone.Clone sign.Request := {
  clone := sign.Request.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::sign::{impl core::marker::StructuralPartialEq for yedoma::sign::Request}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Request.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sign.Request := {
}

/-- [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Request> for yedoma::sign::Request}::eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Request.Insts.CoreCmpPartialEqRequest.eq
  (self : sign.Request) (other : sign.Request) : Result Bool := do
  if self.online = other.online
  then
    if self.approvers = other.approvers
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.mu
          other.mu
      if b
      then
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            self.message other.message
        if b1
        then
          let b2 ←
            core.option.Option.Insts.CoreCmpPartialEqOption.eq
              (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
              self.approved other.approved
          if b2
          then
            let b3 ←
              alloc.vec.partial_eq.PartialEqVec.eq
                items.Name.Insts.CoreCmpPartialEqName self.attempts
                other.attempts
            if b3
            then
              alloc.vec.partial_eq.PartialEqVec.eq
                items.Name.Insts.CoreCmpPartialEqName self.gates other.gates
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Request> for yedoma::sign::Request}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
impl_def sign.Request.Insts.CoreCmpPartialEqRequest : core.cmp.PartialEq
  sign.Request sign.Request := {
  eq := sign.Request.Insts.CoreCmpPartialEqRequest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    sign.Request.Insts.CoreCmpPartialEqRequest
}

/-- [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Request}::assert_fields_are_eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Request.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sign.Request) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Request}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Request.Insts.CoreCmpEq : core.cmp.Eq sign.Request := {
  partialEqInst := sign.Request.Insts.CoreCmpPartialEqRequest
  assert_fields_are_eq := sign.Request.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Facts}::clone]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Facts.Insts.CoreCloneClone.clone
  (self : sign.Facts) : Result sign.Facts := do
  ok self

/-- Trait implementation: [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Facts}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Facts.Insts.CoreCloneClone : core.clone.Clone sign.Facts := {
  clone := sign.Facts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::sign::{impl core::marker::Copy for yedoma::sign::Facts}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Facts.Insts.CoreMarkerCopy : core.marker.Copy sign.Facts := {
  cloneInst := sign.Facts.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::sign::{impl core::marker::StructuralPartialEq for yedoma::sign::Facts}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Facts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sign.Facts := {
}

/-- [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Facts> for yedoma::sign::Facts}::eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Facts.Insts.CoreCmpPartialEqFacts.eq
  (self : sign.Facts) (other : sign.Facts) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rid
      other.rid
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize self.index
        other.index
    if b1
    then
      let b2 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize 
          self.bits other.bits
      if b2
      then
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize 
          self.long other.long
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Facts> for yedoma::sign::Facts}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
impl_def sign.Facts.Insts.CoreCmpPartialEqFacts : core.cmp.PartialEq sign.Facts
  sign.Facts := {
  eq := sign.Facts.Insts.CoreCmpPartialEqFacts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    sign.Facts.Insts.CoreCmpPartialEqFacts
}

/-- [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Facts}::assert_fields_are_eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Facts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sign.Facts) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Facts}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Facts.Insts.CoreCmpEq : core.cmp.Eq sign.Facts := {
  partialEqInst := sign.Facts.Insts.CoreCmpPartialEqFacts
  assert_fields_are_eq := sign.Facts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Want}::clone]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Want.Insts.CoreCloneClone.clone
  (self : sign.Want) : Result sign.Want := do
  ok self

/-- Trait implementation: [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Want}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Want.Insts.CoreCloneClone : core.clone.Clone sign.Want := {
  clone := sign.Want.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::sign::{impl core::marker::Copy for yedoma::sign::Want}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Want.Insts.CoreMarkerCopy : core.marker.Copy sign.Want := {
  cloneInst := sign.Want.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::sign::{impl core::marker::StructuralPartialEq for yedoma::sign::Want}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Want.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sign.Want := {
}

/-- [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Want> for yedoma::sign::Want}::eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Want.Insts.CoreCmpPartialEqWant.eq
  (self : sign.Want) (other : sign.Want) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | sign.Want.Top __self_0 __self_1 __self_2 __self_3 =>
      match other with
      | sign.Want.Top __arg1_0 __arg1_1 __arg1_2 __arg1_3 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then
            let b2 ← lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
            if b2
            then lift (core.cmp.impls.PartialEqUsize.eq __self_3 __arg1_3)
            else ok false
          else ok false
        else ok false
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Shifts __self_0 __self_1 __self_2 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts __arg1_0 __arg1_1 __arg1_2 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
          else ok false
        else ok false
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Inner __self_0 __self_1 __self_2 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner __arg1_0 __arg1_1 __arg1_2 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
          else ok false
        else ok false
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Outer __self_0 __self_1 __self_2 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer __arg1_0 __arg1_1 __arg1_2 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
          else ok false
        else ok false
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Masks __self_0 __self_1 __self_2 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks __arg1_0 __arg1_1 __arg1_2 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
          else ok false
        else ok false
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Mark __self_0 __self_1 __self_2 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark __arg1_0 __arg1_1 __arg1_2 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
          else ok false
        else ok false
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Low __self_0 __self_1 __self_2 __self_3 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low __arg1_0 __arg1_1 __arg1_2 __arg1_3 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then
            let b2 ← lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
            if b2
            then lift (core.cmp.impls.PartialEqUsize.eq __self_3 __arg1_3)
            else ok false
          else ok false
        else ok false
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Band __self_0 __self_1 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
      | sign.Want.Release _ _ _ _ => fail panic
    | sign.Want.Release __self_0 __self_1 __self_2 __self_3 =>
      match other with
      | sign.Want.Top _ _ _ _ => fail panic
      | sign.Want.Shifts _ _ _ => fail panic
      | sign.Want.Inner _ _ _ => fail panic
      | sign.Want.Outer _ _ _ => fail panic
      | sign.Want.Masks _ _ _ => fail panic
      | sign.Want.Mark _ _ _ => fail panic
      | sign.Want.Low _ _ _ _ => fail panic
      | sign.Want.Band _ _ => fail panic
      | sign.Want.Release __arg1_0 __arg1_1 __arg1_2 __arg1_3 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          let b1 ← lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
          if b1
          then
            let b2 ← lift (core.cmp.impls.PartialEqUsize.eq __self_2 __arg1_2)
            if b2
            then lift (core.cmp.impls.PartialEqUsize.eq __self_3 __arg1_3)
            else ok false
          else ok false
        else ok false
  else ok false

/-- Trait implementation: [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Want> for yedoma::sign::Want}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
impl_def sign.Want.Insts.CoreCmpPartialEqWant : core.cmp.PartialEq sign.Want
  sign.Want := {
  eq := sign.Want.Insts.CoreCmpPartialEqWant.eq
  ne := core.cmp.PartialEq.ne.trait_default
    sign.Want.Insts.CoreCmpPartialEqWant
}

/-- [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Want}::assert_fields_are_eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Want.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sign.Want) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Want}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Want.Insts.CoreCmpEq : core.cmp.Eq sign.Want := {
  partialEqInst := sign.Want.Insts.CoreCmpPartialEqWant
  assert_fields_are_eq := sign.Want.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [yedoma::sign::{impl core::default::Default for yedoma::sign::Places}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Places.Insts.CoreDefaultDefault : core.default.Default sign.Places
  := {
  default := sign.Places.Insts.CoreDefaultDefault.default
}

/-- [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Stage}::clone]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Stage.Insts.CoreCloneClone.clone
  (self : sign.Stage) : Result sign.Stage := do
  ok self

/-- Trait implementation: [yedoma::sign::{impl core::clone::Clone for yedoma::sign::Stage}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Stage.Insts.CoreCloneClone : core.clone.Clone sign.Stage := {
  clone := sign.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::sign::{impl core::marker::Copy for yedoma::sign::Stage}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Stage.Insts.CoreMarkerCopy : core.marker.Copy sign.Stage := {
  cloneInst := sign.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::sign::{impl core::marker::StructuralPartialEq for yedoma::sign::Stage}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sign.Stage := {
}

/-- Trait implementation: [yedoma::sign::{impl core::cmp::PartialEq<yedoma::sign::Stage> for yedoma::sign::Stage}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
impl_def sign.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq sign.Stage
  sign.Stage := {
  eq := sign.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    sign.Stage.Insts.CoreCmpPartialEqStage
}

/-- [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Stage}::assert_fields_are_eq]:
    Source: 'yedoma/src/sign.rs' -/
def _root_.yedoma.sign.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sign.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::sign::{impl core::cmp::Eq for yedoma::sign::Stage}]
    Source: 'yedoma/src/sign.rs' -/
@[reducible]
def _root_.yedoma.sign.Stage.Insts.CoreCmpEq : core.cmp.Eq sign.Stage := {
  partialEqInst := sign.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq := sign.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

end yedoma
