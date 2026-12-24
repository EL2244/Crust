-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCoresRelease.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : nunatak_cores.Ext]

/-- [nunatak_cores::party::release::{nunatak_cores::party::Party}::due]:
    Source: 'nunatak-cores/src/party/release.rs' -/
def _root_.nunatak_cores.party.release.Party.due
  (self : party.Party) (bytes : Slice Std.U8) :
  Result (Option (Array Std.U8 48#usize))
  := do
  let i := Slice.len bytes
  if i < party.ENTRY
  then ok none
  else
    let i1 ← Slice.index_usize bytes 0#usize
    if i1 != party.NEXT
    then ok none
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 1#usize, «end» := 9#usize }
      let i2 ← Slice.index_usize bytes 9#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let o ← pool.Pool.attempt self.pool s i3
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Open)
            self.pool.attempts val
        match o1.flight with
        | none => ok none
        | some f =>
          if f.sent <= self.share.group.profile.stages
          then ok none
          else
            let out := Array.repeat 48#usize 0#u8
            let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                f.view.c_tilde { «end» := 48#usize }
            let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
            let out1 := to_slice_mut_back s3
            ok (some out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (Array Std.U8 48#usize) residual

/-- [nunatak_cores::party::release::{nunatak_cores::party::Party}::entry_told]:
    Source: 'nunatak-cores/src/party/release.rs' -/
def _root_.nunatak_cores.party.release.Party.entry_told
  (self : party.Party) (approval : party.Approval) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) (told : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let due ← party.release.Party.due self bytes
  let (r, self1, out1) ← party.Party.entry self approval bytes out
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match due with
    | none => ok (core.result.Result.Ok val, self1, out1, told)
    | some hash =>
      let told1 ← alloc.vec.Vec.push told hash
      ok (core.result.Result.Ok val, self1, out1, told1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self1, out1, told)

/-- [nunatak_cores::party::release::{nunatak_cores::party::Party}::sign_and_tell]: loop body 0:
    Source: 'nunatak-cores/src/party/release.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.party.release.Party.sign_and_tell_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (entries : Slice Std.U8) (self : party.Party) (out : alloc.vec.Vec Std.U8)
  (told : alloc.vec.Vec (Array Std.U8 48#usize)) («at» : Std.Usize)
  (count : Std.Usize) (state : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow (party.Party × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (Array Std.U8 48#usize)) × Std.Usize × Std.Usize × (core.result.Result Unit
    seed_engine.Abort)) (party.Party × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (Array Std.U8 48#usize)) × (core.result.Result Unit seed_engine.Abort)))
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
      let (r, self1, out1, told1) ←
        party.release.Party.entry_told self
          { kid := a, tr := a1, message := a2, mu := a3 } s out told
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
            ok (cont (self1, out1, told1, at1, count1, core.result.Result.Err
              seed_engine.Abort.Malformed))
          else ok (cont (self1, out1, told1, at1, count1, state1))
        else ok (cont (self1, out1, told1, at1, count1, state1))
      else ok (cont (self1, out1, told1, at1, count1, state1))
    else ok (done (self, out, told, state))
  else ok (done (self, out, told, state))

/-- [nunatak_cores::party::release::{nunatak_cores::party::Party}::sign_and_tell]: loop 0:
    Source: 'nunatak-cores/src/party/release.rs' -/
@[rust_loop]
def _root_.nunatak_cores.party.release.Party.sign_and_tell_loop
  (self : party.Party) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (entries : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
  (told : alloc.vec.Vec (Array Std.U8 48#usize)) («at» : Std.Usize)
  (count : Std.Usize) (state : core.result.Result Unit seed_engine.Abort) :
  Result (party.Party × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.U8
    48#usize)) × (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (self1, out1, told1, at1, count1, state1) =>
      party.release.Party.sign_and_tell_loop.body a a1 a2 a3 entries self1 out1
      told1 at1 count1 state1)
    (self, out, told, «at», count, state)

/-- [nunatak_cores::party::release::{nunatak_cores::party::Party}::sign_and_tell]:
    Source: 'nunatak-cores/src/party/release.rs' -/
def _root_.nunatak_cores.party.release.Party.sign_and_tell
  (self : party.Party) (approval : party.Approval) (entries : Slice Std.U8) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) seed_engine.Abort) × party.Party)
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
  let (self1, out, told, state1) ←
    party.release.Party.sign_and_tell_loop self approval.kid approval.tr
      approval.message approval.mu entries (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new (Array Std.U8 48#usize)) 0#usize 0#usize state
  match state1 with
  | core.result.Result.Ok _ => ok (core.result.Result.Ok (out, told), self1)
  | core.result.Result.Err why =>
    let p ← pool.Pool.close_flights self1.pool
    ok (core.result.Result.Err why, { self1 with pool := p })

end nunatak_cores
