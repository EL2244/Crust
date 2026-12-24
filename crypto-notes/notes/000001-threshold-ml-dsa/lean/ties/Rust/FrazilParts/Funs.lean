-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilParts.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::key::{frazil::key::Share}::points]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.points
  (self : key.Share) :
  Result ((Slice (alloc.vec.Vec Std.U32)) × (Slice (alloc.vec.Vec Std.U64)) ×
    (Slice Std.U64))
  := do
  let s := alloc.vec.Vec.deref self.lanes
  let s1 := alloc.vec.Vec.deref self.ring
  let s2 := alloc.vec.Vec.deref self.gamma
  ok (s, s1, s2)

/-- [frazil::keygen::{frazil::keygen::Keygen}::named]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.named
  (p : profile.Profile) (keys : seed_engine.keys.Keys)
  (kid : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let r ← keygen.Keygen.started p keys fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (party1, _) := val
    let salt ← seed_engine.name.Salt.draw keys kid fresh
    let a ← seed_engine.name.Salt.impl.bytes salt
    let s ← lift (Array.to_slice a)
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let (o, o1) := core.option.Option.take party1.waiting
    match o with
    | none => ok (core.result.Result.Ok ({ party1 with waiting := o1 }, out))
    | some p1 =>
      let (_, plan) := p1
      ok (core.result.Result.Ok
        ({ party1 with waiting := (some (salt, plan)) }, out))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil::keygen::{frazil::keygen::Host}::named]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Host.named
  (self : keygen.Host) (kid : Array Std.U8 64#usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × keygen.Host)
  := do
  let (o, o1) := core.option.Option.take self.plan
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with plan := o1 })
  | some plan =>
    let i := Slice.len messages
    if i != self.terms.n
    then
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with plan := o1 })
    else
      let preparers ← profile.Profile.all self.profile
      let r ← keygen.salts messages
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let a ←
          seed_engine.name.Request.name
            {
              kid,
              setup := self.setup,
              preparers,
              outsiders := 0#u32,
              body := (alloc.vec.Vec.new Std.U8),
              salts := val
            } s
        let r1 ← seed_engine.relay.Relay.new plan a
        let v ←
          seed_engine.name.Request.encode
            {
              kid,
              setup := self.setup,
              preparers,
              outsiders := 0#u32,
              body := (alloc.vec.Vec.new Std.U8),
              salts := val
            }
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            v self.terms.n
        ok (core.result.Result.Ok v1,
          { self with plan := o1, relay := (some r1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r1, { self with plan := o1 })

end frazil
