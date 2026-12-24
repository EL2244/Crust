-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::describe::{rime::describe::Description}::key]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.Description.key
  (self : describe.Description) (j : Std.U16) : Result (Slice Std.U8) := do
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i1
  ok (alloc.vec.Vec.deref v)

/-- [rime::describe::identity_verify]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.identity_verify
  (vk : Slice Std.U8) (context : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  let v ← pack.join s context
  let s1 := alloc.vec.Vec.deref v
  ext.verify vk s1 msg sig

/-- [rime::describe::place_of]: loop body 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop_body]
def _root_.rime.describe.place_of_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (vk : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    if found = 0#u16
    then
      let v ← Slice.index_usize keys j
      let s := alloc.vec.Vec.deref v
      let b ← wipe.same s vk
      if b
      then
        let i ← lift (UScalar.cast .U16 j)
        let found1 ← i + 1#u16
        ok (cont (iter1, found1))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [rime::describe::place_of]: loop 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop]
def _root_.rime.describe.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (vk : Slice Std.U8) (found : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, found1) => describe.place_of_loop.body keys vk iter1 found1)
    (iter, found)

/-- [rime::describe::place_of]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.place_of
  (keys : Slice (alloc.vec.Vec Std.U8)) (vk : Slice Std.U8) :
  Result Std.U16
  := do
  let i := Slice.len keys
  describe.place_of_loop { start := 0#usize, «end» := i } keys vk 0#u16

/-- [rime::describe::read_key]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.read_key
  (r : pack.Reader) (b : Slice Std.U8)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Bool × pack.Reader × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (r1, r2) ← pack.Reader.take r b params.IDENTITY
  match r1 with
  | core.result.Result.Ok vk =>
    let s := alloc.vec.Vec.deref keys
    let s1 := alloc.vec.Vec.deref vk
    let i ← describe.place_of s s1
    let keys1 ← alloc.vec.Vec.push keys vk
    ok (decide (i = 0#u16), r2, keys1)
  | core.result.Result.Err _ => ok (false, r2, keys)

/-- [rime::describe::read_keys]: loop body 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop_body]
def _root_.rime.describe.read_keys_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.U16) (r : pack.Reader)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × pack.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool) (pack.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (r, keys, ok1))
  | some _ =>
    if ok1
    then
      let (ok2, r1, keys1) ← describe.read_key r b keys
      ok (cont (iter1, r1, keys1, ok2))
    else ok (cont (iter1, r, keys, false))

/-- [rime::describe::read_keys]: loop 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop]
def _root_.rime.describe.read_keys_loop
  (iter : core.ops.range.Range Std.U16) (r : pack.Reader) (b : Slice Std.U8)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result (pack.Reader × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, r1, keys1, ok2) => describe.read_keys_loop.body b iter1 r1
      keys1 ok2)
    (iter, r, keys, ok1)

/-- [rime::describe::read_keys]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.read_keys
  (r : pack.Reader) (b : Slice Std.U8) (n : Std.U16) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    pack.Reader)
  := do
  let (r1, keys, ok1) ←
    describe.read_keys_loop { start := 0#u16, «end» := n } r b
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
  if ok1
  then ok (core.result.Result.Ok keys, r1)
  else ok (core.result.Result.Err Abort.Malformed, r1)

/-- [rime::describe::read_attempts]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.read_attempts
  (r : pack.Reader) (b : Slice Std.U8) (byte : Std.U8) :
  Result ((core.result.Result Std.U16 Abort) × pack.Reader)
  := do
  let i ← byte % 64#u8
  if i >= 32#u8
  then pack.Reader.word r b
  else ok (core.result.Result.Ok 0#u16, r)

/-- [rime::describe::fits]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.fits
  (byte : Std.U8) (t : Std.U8) (k : Std.U16) (attempts : Std.Usize) :
  Result Bool
  := do
  let i ← byte % 64#u8
  if i < 32#u8
  then ok true
  else
    let i1 ← lift (core.convert.num.FromU16U8.from t)
    if k > i1
    then
      let i2 ← lift (core.convert.num.FromUsizeU16.from k)
      ok (i2 <= attempts)
    else ok false

/-- [rime::describe::serves]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.serves
  (form : params.Form) (byte : Std.U8) (t : Std.U8) : Result Bool := do
  let i ← byte % 32#u8
  let o ← params.Suite.of i
  let shaped1 ←
    core.option.Option.is_some_and P.Insts.CoreOpsFunctionFnOnceTupleSuiteBool
      o (params.Suite.shaped)
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Masked
  if b
  then
    let i1 ← byte % 128#u8
    if i1 < 64#u8
    then if shaped1
         then ok (byte >= 128#u8)
         else ok true
    else
      let b1 ←
        params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Masked
      if b1
      then
        if t >= 3#u8
        then if shaped1
             then ok (byte >= 128#u8)
             else ok true
        else ok false
      else ok false
  else
    let b1 ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Flags
    if b1
    then
      let i1 ← byte % 128#u8
      if i1 < 64#u8
      then if shaped1
           then ok (byte >= 128#u8)
           else ok true
      else
        let b2 ←
          params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Masked
        if b2
        then
          if t >= 3#u8
          then if shaped1
               then ok (byte >= 128#u8)
               else ok true
          else ok false
        else ok false
    else
      if byte < 32#u8
      then
        let i1 ← byte % 128#u8
        if i1 < 64#u8
        then if shaped1
             then ok (byte >= 128#u8)
             else ok true
        else
          let b2 ←
            params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Masked
          if b2
          then
            if t >= 3#u8
            then if shaped1
                 then ok (byte >= 128#u8)
                 else ok true
            else ok false
          else ok false
      else ok false

/-- [rime::describe::row_of]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.row_of
  (byte : Std.U8) (t : Std.U8) (n : Std.U8) (k : Std.U16) :
  Result (Option params.Row)
  := do
  let i ← byte % 32#u8
  let o ← params.Suite.of i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← core.convert.IntoFrom.into core.convert.FromU16U8 t
    let i2 ← core.convert.IntoFrom.into core.convert.FromU16U8 n
    let o1 ← params.Row.find val i1 i2
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let f ← params.Row.form val1
      let b ← describe.serves f byte t
      if b
      then
        let b1 ← describe.fits byte t k val1.attempts
        if b1
        then
          let i3 ← byte % 128#u8
          let i4 ← byte % 64#u8
          if i4 >= 32#u8
          then
            let i5 ← lift (core.convert.num.FromUsizeU16.from k)
            ok (some
              {
                val1
                  with
                  bound := (byte >= 128#u8),
                  wanted := (i3 >= 64#u8),
                  attempts := i5
              })
          else
            ok (some
              { val1 with bound := (byte >= 128#u8), wanted := (i3 >= 64#u8) })
        else ok none
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        params.Row residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      params.Row residual

/-- [rime::describe::read_row]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.read_row
  (r : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result params.Row Abort) × pack.Reader)
  := do
  let (r1, r2) ← pack.Reader.array 5#usize r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Array.index_usize val 1#usize
    let (r3, r4) ← describe.read_attempts r2 b i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 ← Array.index_usize val 4#usize
      let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
      let (r5, r6) ← pack.Reader.skip r4 b i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 ← Array.index_usize val 0#usize
        if i3 != 1#u8
        then ok (core.result.Result.Err Abort.Malformed, r6)
        else
          let i4 ← Array.index_usize val 1#usize
          let i5 ← Array.index_usize val 2#usize
          let i6 ← Array.index_usize val 3#usize
          let o ← describe.row_of i4 i5 i6 val1
          match o with
          | none => ok (core.result.Result.Err Abort.Malformed, r6)
          | some row => ok (core.result.Result.Ok row, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            params.Row (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          params.Row (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        params.Row (core.convert.FromSame Abort) residual
    ok (r3, r2)

/-- [rime::describe::description_id]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.description_id
  (description : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        100#u8, 101#u8, 115#u8, 99#u8, 114#u8, 105#u8, 112#u8, 116#u8, 105#u8,
        111#u8, 110#u8
        ]))
  let f ← frame.hk s
  let f1 ← frame.Framed.part f description
  frame.Framed.public 64#usize f1

/-- [rime::describe::{rime::describe::Description}::read]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.Description.read
  (b : Slice Std.U8) :
  Result (core.result.Result describe.Description Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← describe.read_row r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← describe.read_keys r2 b val.n
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pack.Reader.done r4 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 b
        let a ← describe.description_id b
        ok (core.result.Result.Ok
          { bytes := v, row := val, keys := val1, pid := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          describe.Description (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        describe.Description (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      describe.Description (core.convert.FromSame Abort) residual

/-- [rime::describe::identity_seed]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.identity_seed
  (seed : Array Std.U8 32#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8, 116#u8, 121#u8
        ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  frame.Framed.secret 32#usize f1

/-- [rime::describe::identity_key]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.identity_key
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let w ← describe.identity_seed seed
  let vk ← ext.identity w
  let i := alloc.vec.Vec.len vk
  if i = params.IDENTITY
  then ok (core.result.Result.Ok vk)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime::describe::{rime::describe::Description}::party_of]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.Description.party_of
  (self : describe.Description) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result Std.U16 Abort)
  := do
  let s := alloc.vec.Vec.deref self.keys
  let r ← describe.identity_key seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let w ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
    let s1 := alloc.vec.Vec.deref w
    let i ← describe.place_of s s1
    if i = 0#u16
    then ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Ok i)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U16 (core.convert.FromSame Abort) residual

/-- [rime::describe::identity_sign]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.identity_sign
  (seed : Array Std.U8 32#usize) (context : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let w ← describe.identity_seed seed
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  let v ← pack.join s context
  let s1 := alloc.vec.Vec.deref v
  let o ← ext.sign w s1 msg rnd
  match o with
  | none => ok (core.result.Result.Err Abort.Nobody)
  | some sig => ok (core.result.Result.Ok sig)

/-- [rime::describe::{impl core::clone::Clone for rime::describe::Options}::clone]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.Options.Insts.CoreCloneClone.clone
  (self : describe.Options) : Result describe.Options := do
  ok self

/-- Trait implementation: [rime::describe::{impl core::clone::Clone for rime::describe::Options}]
    Source: 'rime/src/describe.rs' -/
@[reducible]
def _root_.rime.describe.Options.Insts.CoreCloneClone : core.clone.Clone describe.Options
  := {
  clone := describe.Options.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime::describe::{impl core::marker::Copy for rime::describe::Options}]
    Source: 'rime/src/describe.rs' -/
@[reducible]
def _root_.rime.describe.Options.Insts.CoreMarkerCopy : core.marker.Copy describe.Options
  := {
  cloneInst := describe.Options.Insts.CoreCloneClone
}

/-- Trait implementation: [rime::describe::{impl core::marker::StructuralPartialEq for rime::describe::Options}]
    Source: 'rime/src/describe.rs' -/
@[reducible]
def _root_.rime.describe.Options.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq describe.Options := {
}

/-- [rime::describe::{impl core::cmp::PartialEq<rime::describe::Options> for rime::describe::Options}::eq]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.Options.Insts.CoreCmpPartialEqOptions.eq
  (self : describe.Options) (other : describe.Options) : Result Bool := do
  if self.bound = other.bound
  then
    if self.wanted = other.wanted
    then ok (self.attempts = other.attempts)
    else ok false
  else ok false

/-- Trait implementation: [rime::describe::{impl core::cmp::PartialEq<rime::describe::Options> for rime::describe::Options}]
    Source: 'rime/src/describe.rs' -/
@[reducible]
impl_def describe.Options.Insts.CoreCmpPartialEqOptions : core.cmp.PartialEq
  describe.Options describe.Options := {
  eq := describe.Options.Insts.CoreCmpPartialEqOptions.eq
  ne := core.cmp.PartialEq.ne.trait_default
    describe.Options.Insts.CoreCmpPartialEqOptions
}

/-- [rime::describe::{impl core::cmp::Eq for rime::describe::Options}::assert_fields_are_eq]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.Options.Insts.CoreCmpEq.assert_fields_are_eq
  (self : describe.Options) : Result Unit := do
  ok ()

/-- Trait implementation: [rime::describe::{impl core::cmp::Eq for rime::describe::Options}]
    Source: 'rime/src/describe.rs' -/
@[reducible]
def _root_.rime.describe.Options.Insts.CoreCmpEq : core.cmp.Eq describe.Options := {
  partialEqInst := describe.Options.Insts.CoreCmpPartialEqOptions
  assert_fields_are_eq := describe.Options.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime::describe::{impl core::fmt::Debug for rime::describe::Options}::fmt]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.Options.Insts.CoreFmtDebug.fmt
  (self : describe.Options) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugBool self.bound
  let dyn1 := Dyn.mk _ core.fmt.DebugBool self.wanted
  let dyn2 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU16) self.attempts
  core.fmt.Formatter.debug_struct_field3_finish f (Rust.toStr "Options") (Rust.toStr
    "bound") dyn (Rust.toStr "wanted") dyn1 (Rust.toStr "attempts") dyn2

/-- Trait implementation: [rime::describe::{impl core::fmt::Debug for rime::describe::Options}]
    Source: 'rime/src/describe.rs' -/
@[reducible]
def _root_.rime.describe.Options.Insts.CoreFmtDebug : core.fmt.Debug describe.Options := {
  fmt := describe.Options.Insts.CoreFmtDebug.fmt
}

/-- [rime::describe::join_keys]: loop body 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop_body]
def _root_.rime.describe.join_keys_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::describe::join_keys]: loop 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop]
def _root_.rime.describe.join_keys_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => describe.join_keys_loop.body keys iter1 out1)
    (iter, out)

/-- [rime::describe::join_keys]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.join_keys
  (out : alloc.vec.Vec Std.U8) (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len keys
  describe.join_keys_loop { start := 0#usize, «end» := i } out keys

/-- [rime::describe::whole]: loop body 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop_body]
def _root_.rime.describe.whole_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let v ← Slice.index_usize keys j
    let i := alloc.vec.Vec.len v
    ok (cont (iter1, ok1 && (i = params.IDENTITY)))

/-- [rime::describe::whole]: loop 0:
    Source: 'rime/src/describe.rs' -/
@[rust_loop]
def _root_.rime.describe.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => describe.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [rime::describe::whole]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.whole (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  describe.whole_loop { start := 0#usize, «end» := i } keys true

/-- [rime::describe::describe_with]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.describe_with
  (suite : params.Suite) (options : describe.Options) (t : Std.U8)
  («name» : Slice Std.U8) (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len «name»
  if i > 255#usize
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let i1 := Slice.len keys
    if i1 > 255#usize
    then ok (alloc.vec.Vec.new Std.U8)
    else
      let b ← describe.whole keys
      if b
      then
        let i2 ← params.Suite.byte suite
        let i3 ← lift (core.convert.num.FromU8Bool.from options.bound)
        let i4 ← 128#u8 * i3
        let i5 ← i2 + i4
        let i6 ← lift (core.convert.num.FromU8Bool.from options.wanted)
        let i7 ← 64#u8 * i6
        let i8 ← i5 + i7
        let i9 ←
          lift (core.convert.num.FromU8Bool.from (options.attempts != 0#u16))
        let i10 ← 32#u8 * i9
        let byte ← i8 + i10
        let i11 := Slice.len keys
        let i12 ← lift (UScalar.cast .U8 i11)
        let i13 := Slice.len «name»
        let i14 ← lift (UScalar.cast .U8 i13)
        let attempts ← lift (core.num.U16.to_le_bytes options.attempts)
        let s ←
          lift (Array.to_slice
            (Array.make 5#usize [ 1#u8, byte, t, i12, i14 ]))
        let i15 ←
          lift (core.convert.num.FromUsizeBool.from (options.attempts !=
            0#u16))
        let i16 ← 2#usize * i15
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) attempts
            { «end» := i16 }
        let v ← pack.join s s1
        let s2 := alloc.vec.Vec.deref v
        let v1 ← pack.join s2 «name»
        describe.join_keys v1 keys
      else ok (alloc.vec.Vec.new Std.U8)

/-- [rime::describe::describe]:
    Source: 'rime/src/describe.rs' -/
def _root_.rime.describe.describe
  (suite : params.Suite) (bound : Bool) (t : Std.U8) («name» : Slice Std.U8)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  describe.describe_with suite { bound, wanted := false, attempts := 0#u16 } t
    «name» keys

end rime
