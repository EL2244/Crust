-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Lib
import Rust.Freshet.Funs.Members
import Rust.Freshet.Funs.Table
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::card::front]:
    Source: 'freshet/src/card.rs' -/
def _root_.freshet.card.front
  (tab : Array Std.U8 64#usize) (terms : table.Terms) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice tab)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let v ← table.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [freshet::card::statement]:
    Source: 'freshet/src/card.rs' -/
def _root_.freshet.card.statement
  (members1 : members.Members) (tab : Array Std.U8 64#usize)
  (terms : table.Terms) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) members.VOUCH
  let s ← lift (Array.to_slice members1.hash)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let v ← card.front tab terms
  let s1 := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [freshet::card::salted]:
    Source: 'freshet/src/card.rs' -/
def _root_.freshet.card.salted
  (salt : Slice Std.U8) (message : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 salt
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out message

/-- [freshet::card::{freshet::card::Carded}::parse]:
    Source: 'freshet/src/card.rs' -/
def _root_.freshet.card.Carded.parse
  (setting1 : setting.Setting) (card1 : Slice Std.U8) :
  Result (core.result.Result (card.Carded × Std.Usize) Abort)
  := do
  let r ← table.Terms.decode setting1 card1 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (terms, «at») := val
    let r1 ← table.Terms.expand terms
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← nilas.commit.digest_from card1 0#usize
      ok (core.result.Result.Ok ({ tab := a, terms, keys := val1 }, «at»))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (card.Carded × Std.Usize) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (card.Carded × Std.Usize) (core.convert.FromSame Abort) residual

/-- [freshet::card::{freshet::card::Carded}::read]:
    Source: 'freshet/src/card.rs' -/
def _root_.freshet.card.Carded.read
  (setting1 : setting.Setting) (card1 : Slice Std.U8) :
  Result (core.result.Result (card.Carded × Std.Usize) Abort)
  := do
  card.Carded.parse setting1 card1

/-- [freshet::card::{freshet::card::Carded}::check]:
    Source: 'freshet/src/card.rs' -/
def _root_.freshet.card.Carded.check
  (setting1 : setting.Setting) (members1 : members.Members) (count : Std.Usize)
  (card1 : Slice Std.U8) :
  Result (core.result.Result card.Carded Abort)
  := do
  let r ← card.Carded.parse setting1 card1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (carded, «at») := val
    let body ← card.statement members1 carded.tab carded.terms
    let s := alloc.vec.Vec.deref body
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) card1
        { start := «at» }
    let b ← members.Members.check members1 setting1 s count s1
    if b
    then ok (core.result.Result.Ok carded)
    else ok (core.result.Result.Err Abort.Signature)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      card.Carded (core.convert.FromSame Abort) residual

/-- [freshet::card::{freshet::card::Carded}::verify]:
    Source: 'freshet/src/card.rs' -/
def _root_.freshet.card.Carded.verify
  (self : card.Carded) (message : Slice Std.U8) (finalization1 : Slice Std.U8)
  :
  Result Bool
  := do
  let r ← table.Terms.view_of self.terms message
  let place ←
    match r with
    | core.result.Result.Ok view => table.Terms.place self.terms view
    | core.result.Result.Err why => ok (core.result.Result.Err why)
  match place with
  | core.result.Result.Ok place1 =>
    let i := Slice.len finalization1
    let i1 ← FINAL_LEN
    if i = i1
    then
      let i2 ← place1 / self.terms.span
      let pk ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          mldsa.verify.PublicKey) self.keys i2
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) finalization1
          { «end» := SALT_LEN }
      let v ← card.salted s1 message
      let s2 := alloc.vec.Vec.deref v
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) finalization1
          { start := SALT_LEN }
      mldsa.verify.PublicKey.verify pk s s2 s3
    else ok false
  | core.result.Result.Err _ => ok false

end freshet
