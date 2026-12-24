-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWiderBound.Types
import Rust.RimeWiderBound.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Bound]

/-- [rime_wider::keygen::bound::relabel]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.relabel
  (bytes : Slice Std.U8) (row : params.Row) : Result (Slice Std.U8) := do
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
      { «end» := 5#usize }
  let a ← params.Row.name row
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let bytes1 := index_mut_back s2
  let i ← keygen.NAME
  let (s3, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
      { start := 5#usize, «end» := i }
  let a1 ← params.Row.digest row
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  ok (index_mut_back1 s5)

/-- [rime_wider::named::bound::OPTION]
    Source: 'rime-wider/src/named/bound.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.bound.OPTION : Std.U8 := 128#u8

/-- [rime_wider::named::bound::marked]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.marked
  (row : params.Row) : Result (core.result.Result params.Row Abort) := do
  let (t, b) ←
    match row.test with
    | params.Test.Matched _ _ _ _ => ok (row.test, false)
    | params.Test.Own _ _ _ _ _ => ok (row.test, false)
    | params.Test.None => ok (params.Test.None, true)
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let out ← params.Row.Insts.CoreCloneClone.clone { row with test := t }
    let i ← lift (out.form ||| named.bound.OPTION)
    ok (core.result.Result.Ok { out with form := i })

/-- [rime_wider::named::bound::named]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.named
  (bytes : Slice Std.U8) : Result (core.result.Result params.Row Abort) := do
  let i := Slice.len bytes
  if i < 5#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize bytes 0#usize
    if i1 < named.bound.OPTION
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← Slice.index_usize bytes 0#usize
      let i3 ← i2 - named.bound.OPTION
      let i4 ← Slice.index_usize bytes 1#usize
      let i5 ← Slice.index_usize bytes 2#usize
      let i6 ← Slice.index_usize bytes 3#usize
      let i7 ← Slice.index_usize bytes 4#usize
      let s ← lift (Array.to_slice (Array.make 5#usize [ i3, i4, i5, i6, i7 ]))
      let o ← params.Row.named s
      match o with
      | none => ok (core.result.Result.Err Abort.Malformed)
      | some row => named.bound.marked row

/-- [rime_wider::named::bound::unmarked]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.unmarked (row : params.Row) : Result params.Row := do
  let out ← params.Row.Insts.CoreCloneClone.clone row
  let i ← lift (~~~ named.bound.OPTION)
  let i1 ← lift (out.form &&& i)
  ok { out with form := i1 }

/-- [rime_wider::keygen::bound::keys]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.keys
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Setup Abort)
  := do
  let r ← named.bound.named description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len description
    let i1 ← keygen.NAME
    if i < i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← keygen.NAME
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) description
          { start := 5#usize, «end» := i2 }
      let a ← params.Row.digest val
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1
      if b
      then ok (core.result.Result.Err Abort.Refused)
      else
        let plain ← alloc.slice.Slice.to_vec core.clone.CloneU8 description
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut plain)
        let r1 ← named.bound.unmarked val
        let s3 ← keygen.bound.relabel s2 r1
        let plain1 := deref_mut_back s3
        let s4 := alloc.vec.Vec.deref plain1
        let r2 ← keygen.Setup.keys s4
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a1 ← labels.description description
          ok (core.result.Result.Ok { val1 with did := a1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.Setup (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Setup (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::bound::describe]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.describe
  (row : params.Row) (enrolments : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← keygen.describe row enrolments
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
    let r1 ← named.bound.marked row
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ← keygen.bound.relabel s val1
      let val2 := deref_mut_back s1
      ok (core.result.Result.Ok val2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::bound::relay]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.relay
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Relay Abort)
  := do
  let r ← keygen.bound.keys description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← keygen.Setup.listed val
    let r1 ← named.bound.marked s.row
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keygen.Relay.on s val1
      ok (core.result.Result.Ok r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Relay (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Relay (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::bound::{rime_wider::keygen::bound::KeyGen}::start]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.KeyGen.start
  (seed : Array Std.U8 64#usize) (i : Std.U16) (description : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← keygen.bound.keys description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← keygen.Setup.listed val
    let r1 ← keygen.KeyGen.begin s seed i fresh
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (run, out) := val1
      ok (core.result.Result.Ok (run, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime_wider::keygen::bound::certify]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.certify
  (k : keygen.KeyGen) (request : Slice Std.U8) :
  Result (core.result.Result keygen.bound.Next Abort)
  := do
  let r ← keygen.KeyGen.split k request 7#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← labels.view k.view 7#u8 request
    let s := alloc.vec.Vec.deref val
    let (r1, k1) ← keygen.KeyGen.load { k with view := a } s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← named.bound.marked k1.s.row
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut k1.record)
        let s2 ← keygen.bound.relabel s1 val2
        let v := deref_mut_back s2
        let s3 := alloc.vec.Vec.deref v
        let r3 ← group.Group.read_row s3 val2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let a1 ← labels.key_identifier k1.s.did k1.first k1.rho val3.gid
          match k1.signer with
          | none => ok (core.result.Result.Err Abort.Refused)
          | some p =>
            let (r4, k2) ←
              keygen.KeyGen.entry
                {
                  k1
                    with
                    round := 8#u8,
                    kid := a1,
                    record := v,
                    signer := (some { p with g := val3 })
                } 8#u8 val1
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              ok (core.result.Result.Ok (keygen.bound.Next.Send k2 val4))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.bound.Next (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.bound.Next (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.bound.Next (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.bound.Next (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.bound.Next (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::bound::{rime_wider::keygen::bound::KeyGen}::on_reply]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.KeyGen.on_reply
  (self : keygen.bound.KeyGen) (request : Slice Std.U8) :
  Result (core.result.Result (named.Heard keygen.bound.KeyGen
    keygen.bound.Next) Abort)
  := do
  let r ← keygen.KeyGen.fits self request
  match r with
  | core.result.Result.Ok _ =>
    if self.round = 7#u8
    then
      let r1 ← keygen.bound.certify self request
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (named.Heard.Done val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.Heard keygen.bound.KeyGen keygen.bound.Next)
          (core.convert.FromSame Abort) residual
    else
      let r1 ← keygen.KeyGen.reply self request
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | keygen.Next.Send run out =>
          ok (core.result.Result.Ok (named.Heard.Done (keygen.bound.Next.Send
            run out)))
        | keygen.Next.Done p record certificate =>
          ok (core.result.Result.Ok (named.Heard.Done (keygen.bound.Next.Done p
            record certificate)))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.Heard keygen.bound.KeyGen keygen.bound.Next)
          (core.convert.FromSame Abort) residual
  | core.result.Result.Err why =>
    ok (core.result.Result.Ok (named.Heard.Back self why))

/-- [rime_wider::keygen::bound::check_record]:
    Source: 'rime-wider/src/keygen/bound.rs' -/
def _root_.rime_wider.keygen.bound.check_record
  (description : Slice Std.U8) (record : Slice Std.U8)
  (certificate : Slice Std.U8) :
  Result (core.result.Result named.bound.Group Abort)
  := do
  let r ← keygen.bound.keys description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← named.bound.marked val.row
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keygen.checked val val1 record certificate
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok val2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          named.bound.Group (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        named.bound.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      named.bound.Group (core.convert.FromSame Abort) residual

/-- [rime_wider::labels::bound::HANDLE]
    Source: 'rime-wider/src/labels/bound.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.labels.bound.HANDLE : Std.Usize := 48#usize

/-- [rime_wider::named::bound::OFFER]
    Source: 'rime-wider/src/named/bound.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.bound.OFFER : Std.U8 := 0#u8

/-- [rime_wider::named::bound::{rime_wider::named::bound::Group}::read]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Group.read
  (record : Slice Std.U8) :
  Result (core.result.Result named.bound.Group Abort)
  := do
  let r ← named.bound.named record
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← group.Group.read_row record val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok val1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        named.bound.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      named.bound.Group (core.convert.FromSame Abort) residual

/-- [rime_wider::named::bound::{rime_wider::named::bound::Group}::public_key]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Group.public_key
  (self : named.bound.Group) : Result (Slice Std.U8) := do
  group.Group.public_key self

/-- [rime_wider::named::bound::{rime_wider::named::bound::Group}::id]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Group.id
  (self : named.bound.Group) : Result (Array Std.U8 64#usize) := do
  group.Group.id self

/-- [rime_wider::named::bound::{rime_wider::named::bound::Group}::row]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Group.row (self : named.bound.Group) : Result params.Row := do
  let r ← group.Group.impl.row self
  named.bound.unmarked r

/-- [rime_wider::named::bound::deal]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.deal
  (row : params.Row) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let r ← named.bound.marked row
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => dealer.deal val keys seed
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [rime_wider::named::bound::{rime_wider::named::bound::Offered}::awaits]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Offered.awaits
  (self : named.bound.Offered) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.name)
  named.head named.COMMIT 0#u16 s

/-- [rime_wider::named::bound::{rime_wider::named::bound::Committed}::awaits]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Committed.awaits
  (self : named.bound.Committed) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.name)
  named.head named.REVEAL 0#u16 s

/-- [rime_wider::party::bound::{rime_wider::party::bound::Listed}::set]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Listed.impl.set
  (self : party.bound.Listed) : Result Std.U64 := do
  ok self.set

/-- [rime_wider::named::bound::{rime_wider::named::bound::Committed}::set]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Committed.set
  (self : named.bound.Committed) : Result Std.U64 := do
  party.bound.Listed.impl.set self.inner

/-- [rime_wider::named::bound::{rime_wider::named::bound::Revealed}::awaits]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Revealed.awaits
  (self : named.bound.Revealed) : Result (alloc.vec.Vec Std.U8) := do
  let a ← party.Revealed.impl.session self.inner
  let s ← lift (Array.to_slice a)
  named.head named.FLAG 0#u16 s

/-- [rime_wider::named::bound::stands]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.stands
  (request : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) (s : Std.U64)
  (party1 : Std.U16) (value : Slice Std.U8) :
  Result Bool
  := do
  let len := Slice.len value
  let place ← sets.place s party1
  let i := Slice.len request
  let i1 ← len * count
  let i2 ← «at» + i1
  if i < i2
  then ok false
  else
    let b ← sets.has s party1
    if b
    then
      if place >= count
      then ok false
      else
        let i3 ← len * place
        let i4 ← «at» + i3
        let i5 ← place + 1#usize
        let i6 ← len * i5
        let i7 ← «at» + i6
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
            { start := i4, «end» := i7 }
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 value
    else ok false

/-- [rime_wider::named::bound::set_of]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.set_of (request : Slice Std.U8) : Result Std.U64 := do
  let word := Array.repeat 8#usize 0#u8
  let i := Slice.len request
  let i1 ← named.HEAD + 8#usize
  let word1 ←
    if i >= i1
    then
      do
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
      let i2 ← named.HEAD + 8#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
          { start := named.HEAD, «end» := i2 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      ok (to_slice_mut_back s2)
    else ok word
  ok (core.num.U64.from_le_bytes word1)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::load]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.load
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (record : Slice Std.U8) (enrolments : Slice (alloc.vec.Vec Std.U8))
  (parcel : Slice Std.U8) :
  Result (core.result.Result named.bound.Signer Abort)
  := do
  let r ← named.bound.marked row
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← dealer.trusted val record enrolments
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← party.Signer.load_group val1 seed i parcel
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok val2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          named.bound.Signer (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        named.bound.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      named.bound.Signer (core.convert.FromSame Abort) residual

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::load_checking]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.load_checking
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (record : Slice Std.U8) (enrolments : Slice (alloc.vec.Vec Std.U8))
  (parcel : Slice Std.U8) (s : Std.U64) :
  Result (core.result.Result named.bound.Signer Abort)
  := do
  let r ← named.bound.marked row
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← dealer.trusted val record enrolments
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
      let b ← lists.quorums val1.row.t val1.row.n s1 i
      if b
      then
        let r2 ← party.opened val1 seed i parcel
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i1 := alloc.vec.Vec.len val2
          let i2 ← i1 - 64#usize
          let seeds ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              Std.U8) val2 { «end» := i2 }
          let (e, streams) ←
            if val1.row.family = 0#usize
            then
              match val1.row.estimates with
              | params.Estimates.Every _ _ => ok (val1.row.estimates, true)
              | params.Estimates.Family _ _ => ok (val1.row.estimates, false)
            else ok (val1.row.estimates, false)
          if streams
          then
            let r3 ←
              party.Signer.for_set
                { val1 with row := { val1.row with estimates := e } } i seeds s
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array
                  Std.U64 1#usize))
              let ret := alloc.slice.Slice.into_vec y
              let s2 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
              let b1 ←
                party.Signer.checked_in { val3 with «only» := (some ret) } s2
              if b1
              then
                ok (core.result.Result.Ok { val3 with «only» := (some ret) })
              else ok (core.result.Result.Err Abort.Check)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                named.bound.Signer (core.convert.FromSame Abort) residual
          else
            let r3 ←
              party.Signer.unchecked
                { val1 with row := { val1.row with estimates := e } } i seeds
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array
                  Std.U64 1#usize))
              let ret := alloc.slice.Slice.into_vec y
              let s2 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
              let b1 ←
                party.Signer.checked_in { val3 with «only» := (some ret) } s2
              if b1
              then
                ok (core.result.Result.Ok { val3 with «only» := (some ret) })
              else ok (core.result.Result.Err Abort.Check)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                named.bound.Signer (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            named.bound.Signer (core.convert.FromSame Abort) residual
      else ok (core.result.Result.Err Abort.Refused)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        named.bound.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      named.bound.Signer (core.convert.FromSame Abort) residual

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::id]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.id
  (self : named.bound.Signer) : Result (Array Std.U8 64#usize) := do
  let g ← party.Signer.group self
  group.Group.id g

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::party]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.party (self : named.bound.Signer) : Result Std.U16 := do
  party.Signer.party self

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::cached]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.cached (self : named.bound.Signer) : Result Bool := do
  party.Signer.cached self

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::stored]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.stored
  (self : named.bound.Signer) : Result Std.Usize := do
  party.Signer.stored self

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::offer]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.offer
  (self : party.Signer) («name» : Array Std.U8 16#usize)
  (fresh : Array Std.U8 48#usize) :
  Result party.bound.Offered
  := do
  let a ← party.Signer.key self self.i
  let both ← labels.bound.offer self.g.gid self.i a «name» fresh
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) both ()
  let w ← wipe.cut 48#usize s 64#usize
  let handle ←
    ct.open (Array.Insts.CoreMarkerCopy 48#usize core.marker.CopyU8) w
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) both ()
  let w1 ← wipe.cut 64#usize s1 0#usize
  ok { owner := { gid := self.g.gid, i := self.i }, secret := w1, handle }

/-- [rime_wider::party::bound::{rime_wider::party::bound::Offered}::handle]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Offered.impl.handle
  (self : party.bound.Offered) : Result (Slice Std.U8) := do
  ok (Array.to_slice self.handle)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::on_offer]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.on_offer
  (self : named.bound.Signer) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (named.bound.Offered × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let i := Slice.len request
  if i != 32#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
        { «end» := 16#usize }
    let a ← named.bound.Signer.id self
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 16#usize }
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then ok (core.result.Result.Err Abort.Refused)
    else
      let «name» := Array.repeat 16#usize 0#u8
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := 16#usize }
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
      let name1 := to_slice_mut_back s4
      let inner ← party.bound.Signer.offer self name1 fresh
      let i1 ← named.bound.Signer.party self
      let s5 ← lift (Array.to_slice name1)
      let s6 ← party.bound.Offered.impl.handle inner
      let out ← named.headed named.bound.OFFER i1 s5 s6
      ok (core.result.Result.Ok ({ inner, «name» := name1 }, out))

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::commit_on]: loop body 0:
    Source: 'rime-wider/src/party/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.bound.Signer.commit_on_loop.body
  (a : Array Std.U8 64#usize) (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16)
  (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a1 : Array (Std.U64 × Std.U64) 2#usize)
  (a2 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a3 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize)) (t1 : all_live.steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (a7 : Array Std.U64 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (cells : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (nonces : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize)))) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) × Bool) ((wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (alloc.vec.Vec (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cells, nonces, good))
  | some k =>
    let i10 ← params.K * k
    let i11 ← k + 1#usize
    let i12 ← params.K * i11
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 256#usize)) cells { start := i10, «end» := i12 }
    let ((y, fine), s3) ←
      party.attempt
        {
          row :=
            {
              form := i,
              t := i1,
              n := i2,
              f := i3,
              family := i4,
              grid := i5,
              piece := a1,
              noise := a2,
              estimates := e,
              test := t,
              variance := i6,
              bits := i7,
              hidden := i8,
              attempts := i9,
              proved := b
            },
          gid := a3,
          pk := v,
          key := pk,
          fraction := v1,
          salt := a4,
          head := a5,
          origin := a6,
          digests := v2,
          holders := v3,
          low := v4,
          steer := t1,
          nonce := s,
          pad := s1,
          trials := a7
        } a k s2
    let nonces1 ← alloc.vec.Vec.push nonces y
    let v5 := index_mut_back s3
    ok (cont (iter1, v5, nonces1, good && fine))

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::commit_on]: loop 0:
    Source: 'rime-wider/src/party/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.party.bound.Signer.commit_on_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a1 : Array (Std.U64 × Std.U64) 2#usize)
  (a2 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a3 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize)) (t1 : all_live.steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (a7 : Array Std.U64 64#usize)
  (cells : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (nonces : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize)))) (good : Bool) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) ×
    (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))) ×
    Bool)
  := do
  loop
    (fun (iter1, cells1, nonces1, good1) =>
      party.bound.Signer.commit_on_loop.body a i i1 i2 i3 i4 i5 a1 a2 e t i6 i7
      i8 i9 b a3 v pk v1 a4 a5 a6 v2 v3 v4 t1 s s1 a7 iter1 cells1 nonces1
      good1)
    (iter, cells, nonces, good)

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::commit_on]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.commit_on
  (self : party.Signer) (owner : party.Owner)
  (token : wipe.Wiped (Array Std.U8 64#usize)) :
  Result (core.result.Result (party.Committed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let seed ← hash.seed token
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed ()
  let i ← params.Row.padded_len self.g.row
  let pads ← hash.commit_pad self.g.gid self.i s 0#usize self.g.row.attempts i
  let s1 := alloc.vec.Vec.deref pads
  let i1 ← params.K * self.g.row.attempts
  let v ← pack.take s1 self.g.row.bits i1
  let cells ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let (cells1, nonces, good) ←
    party.bound.Signer.commit_on_loop
      { start := 0#usize, «end» := self.g.row.attempts } token self.g.row.form
      self.g.row.t self.g.row.n self.g.row.f self.g.row.family self.g.row.grid
      self.g.row.piece self.g.row.noise self.g.row.estimates self.g.row.test
      self.g.row.variance self.g.row.bits self.g.row.hidden self.g.row.attempts
      self.g.row.proved self.g.gid self.g.pk self.g.key self.g.fraction
      self.g.salt self.g.head self.g.origin self.g.digests self.g.holders
      self.g.low self.g.steer self.g.nonce self.g.pad self.g.trials cells
      (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec (Array Std.I32
      256#usize)))) true
  let b ← ct.open core.core.marker.CopyBool good
  if b
  then
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed ()
    let a ← hash.commit self.g.gid self.i s2
    let digest ←
      ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
    let i2 ← params.Row.padded_len self.g.row
    let i3 ← self.g.row.attempts * i2
    let i4 ← 64#usize + i3
    let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U8) out { «end» := 64#usize }
    let s4 ← lift (Array.to_slice digest)
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let s6 := alloc.vec.Vec.deref cells1
    let out1 := index_mut_back s5
    let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
    let s8 ← pack.put s6 self.g.row.bits s7 64#usize
    let out2 := deref_mut_back s8
    ok (core.result.Result.Ok
      ({ owner, token := token, nonces, seed := seed, digest }, out2))
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::commit_listed]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.commit_listed
  (self : party.Signer) (o : party.bound.Offered) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (party.bound.Listed × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← party.Signer.owns self o.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← pack.Reader.new Abort.Malformed
    let (r2, r3) ← pack.Reader.take r1 request 8#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o1 ← party.signer_set self.g self.i val
      match o1 with
      | none => ok (core.result.Result.Err Abort.Refused)
      | some x =>
        let (set, signers) := x
        let b ← party.Signer.serves self set
        if b
        then
          let i := alloc.vec.Vec.len signers
          let i1 ← labels.bound.HANDLE * i
          let (r4, r5) ← pack.Reader.take r3 request i1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let handles ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
            let r6 ← pack.Reader.done r5 request
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i2 ← sets.place set self.i
              let «at» ← labels.bound.HANDLE * i2
              let i3 ← «at» + labels.bound.HANDLE
              let s ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  Std.U8) handles { start := «at», «end» := i3 }
              let s1 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) 
                  o.handle ()
              let b1 ←
                core.cmp.PartialEq.ne.trait_default
                  (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1
              if b1
              then ok (core.result.Result.Err Abort.Coordinator)
              else
                let a := o.secret
                let s2 := alloc.vec.Vec.deref handles
                let token ← labels.bound.token self.g.gid self.i a set s2 fresh
                let r7 ← party.bound.Signer.commit_on self o.owner token
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let (c, out) := val2
                  ok (core.result.Result.Ok ({ c, set, signers, handles },
                    out))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (party.bound.Listed × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (party.bound.Listed × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (party.bound.Listed × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame Abort) residual
        else ok (core.result.Result.Err Abort.Refused)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.bound.Listed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.bound.Listed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime_wider::party::bound::{rime_wider::party::bound::Offered}::owner]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Offered.impl.owner
  (self : party.bound.Offered) : Result party.Owner := do
  ok self.owner

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::on_commit]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.on_commit
  (self : named.bound.Signer) (o : named.bound.Offered)
  (request : Slice Std.U8) (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (named.Heard named.bound.Offered
    (named.bound.Committed × (alloc.vec.Vec Std.U8))) Abort)
  := do
  let g ← party.Signer.group self
  let r ← group.Group.impl.row g
  let count ← params.Row.signers r
  let o1 ← party.bound.Offered.impl.owner o.inner
  let v ← named.bound.Offered.awaits o
  let s := alloc.vec.Vec.deref v
  let b ← named.Signer.takes self o1 request s
  if b
  then
    let i ← named.HEAD + 8#usize
    let i1 ← named.bound.set_of request
    let i2 ← named.bound.Signer.party self
    let s1 ← party.bound.Offered.impl.handle o.inner
    let b1 ← named.bound.stands request i count i1 i2 s1
    if b1
    then
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := named.HEAD }
      let r1 ← party.bound.Signer.commit_listed self o.inner s2 fresh
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (inner, body) := val
        let i3 ← named.bound.Signer.party self
        let s3 ← lift (Array.to_slice o.name)
        let out ← named.sent named.COMMIT i3 s3 body
        ok (core.result.Result.Ok (named.Heard.Done
          ({ inner, «name» := o.name }, out)))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.Heard named.bound.Offered (named.bound.Committed ×
          (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Ok (named.Heard.Back o Abort.Refused))
  else ok (core.result.Result.Ok (named.Heard.Back o Abort.Refused))

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::gate]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.gate
  (self : party.Signer) (j : Std.U16) (session : Array Std.U8 64#usize)
  («from» : Std.U16) («to» : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a ← party.Signer.key self j
  labels.bound.gate a session «from» «to»

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::covered]: loop body 0:
    Source: 'rime-wider/src/party/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.bound.Signer.covered_loop.body
  (self : party.Signer) (signers : Slice Std.U16)
  (session : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let j ← Slice.index_usize signers m
    if j != self.i
    then
      let toward ← party.bound.Signer.gate self j session j self.i
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v { «end» := 48#usize }
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) toward ()
      let w ← labels.bound.cover session j self.i s1
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let s3 ← wipe.xor s s2
      let v1 := index_mut_back s3
      let i ← «at» + 32#usize
      let (s4, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v1 { start := «at», «end» := i }
      let w1 ← party.bound.Signer.gate self j session self.i j
      let s5 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
      let at1 ← «at» + 32#usize
      let v2 := index_mut_back1 s6
      ok (cont (iter1, v2, at1))
    else ok (cont (iter1, v, «at»))

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::covered]: loop 0:
    Source: 'rime-wider/src/party/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.party.bound.Signer.covered_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Signer)
  (signers : Slice Std.U16) (session : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1, at1) => party.bound.Signer.covered_loop.body self signers
      session iter1 v1 at1)
    (iter, v, «at»)

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::covered]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.covered
  (self : party.Signer) (seed : Array Std.U8 48#usize)
  (signers : Slice Std.U16) (session : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len signers
  let i1 ← i - 1#usize
  let i2 ← 32#usize * i1
  let i3 ← 48#usize + i2
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) out { «end» := 48#usize }
  let s1 ← lift (Array.to_slice seed)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i4 := Slice.len signers
  let v1 := index_mut_back s2
  let v2 ←
    party.bound.Signer.covered_loop { start := 0#usize, «end» := i4 } self
      signers session v1 48#usize
  let s3 := alloc.vec.Vec.deref v2
  alloc.slice.Slice.to_vec core.clone.CloneU8 s3

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::reveal_listed]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.reveal_listed
  (self : party.Signer) (l : party.bound.Listed) (request : Slice Std.U8)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (party.Revealed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← party.Signer.owns self l.c.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← pack.Reader.new Abort.Malformed
    let i := alloc.vec.Vec.len l.signers
    let i1 ← 64#usize * i
    let (r2, r3) ← pack.Reader.take r1 request i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let digests ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
      let i2 ← params.Row.padded_len self.g.row
      let i3 ← self.g.row.attempts * i2
      let (r4, r5) ← pack.Reader.take r3 request i3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let sum ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
        let r6 ← pack.Reader.done r5 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i4 ← sets.place l.set self.i
          let «at» ← 64#usize * i4
          let i5 ← «at» + 64#usize
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) digests { start := «at», «end» := i5 }
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) l.c.digest ()
          let b ←
            core.cmp.PartialEq.ne.trait_default
              (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1
          if b
          then ok (core.result.Result.Err Abort.Coordinator)
          else
            let r7 ← group.Group.mu self.g ctx msg
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s2 := alloc.vec.Vec.deref digests
              let s3 := alloc.vec.Vec.deref sum
              let s4 := alloc.vec.Vec.deref l.handles
              let session ← labels.bound.session self.g.gid val2 l.set s2 s3 s4
              let a := l.c.seed
              let s5 := alloc.vec.Vec.deref l.signers
              let out ← party.bound.Signer.covered self a s5 session
              ok (core.result.Result.Ok
                ({
                   c := l.c,
                   signers := l.signers,
                   set := l.set,
                   mu := val2,
                   session,
                   digests,
                   sum
                 }, out))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (party.Revealed × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_wider::party::bound::{rime_wider::party::bound::Listed}::digest]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Listed.digest
  (self : party.bound.Listed) : Result (Array Std.U8 64#usize) := do
  ok self.c.digest

/-- [rime_wider::party::bound::{rime_wider::party::bound::Listed}::owner]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Listed.owner
  (self : party.bound.Listed) : Result party.Owner := do
  ok self.c.owner

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::on_reveal]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.on_reveal
  (self : named.bound.Signer) (c : named.bound.Committed)
  (request : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (named.Heard named.bound.Committed
    (named.bound.Revealed × (alloc.vec.Vec Std.U8))) Abort)
  := do
  let g ← party.Signer.group self
  let r ← group.Group.impl.row g
  let count ← params.Row.signers r
  let o ← party.bound.Listed.owner c.inner
  let v ← named.bound.Committed.awaits c
  let s := alloc.vec.Vec.deref v
  let b ← named.Signer.takes self o request s
  if b
  then
    let i ← named.bound.Committed.set c
    let i1 ← named.bound.Signer.party self
    let a ← party.bound.Listed.digest c.inner
    let s1 ← lift (Array.to_slice a)
    let b1 ← named.bound.stands request named.HEAD count i i1 s1
    if b1
    then
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := named.HEAD }
      let r1 ← party.bound.Signer.reveal_listed self c.inner s2 ctx msg
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (inner, body) := val
        let i2 ← named.bound.Signer.party self
        let a1 ← party.Revealed.impl.session inner
        let s3 ← lift (Array.to_slice a1)
        let out ← named.sent named.REVEAL i2 s3 body
        ok (core.result.Result.Ok (named.Heard.Done ({ inner }, out)))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.Heard named.bound.Committed (named.bound.Revealed ×
          (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Ok (named.Heard.Back c Abort.Refused))
  else ok (core.result.Result.Ok (named.Heard.Back c Abort.Refused))

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::opened_by]: loop body 0:
    Source: 'rime-wider/src/party/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.party.bound.Signer.opened_by_loop.body
  (self : party.Signer) (signers : Slice Std.U16)
  (session : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (all : wipe.Wiped (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.U8 32#usize))) (wipe.Wiped (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let j ← Slice.index_usize signers m
    if j != self.i
    then
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) all ()
      let w ← party.bound.Signer.gate self j session j self.i
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let s2 ← wipe.xor s s1
      let a := index_mut_back s2
      ok (cont (iter1, a))
    else ok (cont (iter1, all))

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::opened_by]: loop 0:
    Source: 'rime-wider/src/party/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.party.bound.Signer.opened_by_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Signer)
  (signers : Slice Std.U16) (session : Array Std.U8 64#usize)
  (all : wipe.Wiped (Array Std.U8 32#usize)) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, all1) => party.bound.Signer.opened_by_loop.body self signers
      session iter1 all1)
    (iter, all)

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::opened_by]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.opened_by
  (self : party.Signer) (signers : Slice Std.U16)
  (session : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let a := Array.repeat 32#usize 0#u8
  let all ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i := Slice.len signers
  let all1 ←
    party.bound.Signer.opened_by_loop { start := 0#usize, «end» := i } self
      signers session all
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) all1 ()
  wipe.same s bytes

/-- [rime_wider::party::bound::{rime_wider::party::Signer}::flag_gated]:
    Source: 'rime-wider/src/party/bound.rs' -/
def _root_.rime_wider.party.bound.Signer.flag_gated
  (self : party.Signer) (r : party.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result (party.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r1 ← party.Signer.owns self r.c.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := alloc.vec.Vec.len r.signers
    let «end» ← 48#usize * i
    let i1 := Slice.len request
    let i2 ← «end» + 32#usize
    if i1 != i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s := alloc.vec.Vec.deref r.signers
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := «end» }
      let b ← party.bound.Signer.opened_by self s r.session s1
      if b
      then
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
            { «end» }
        party.Signer.flag self r s2
      else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::on_flag]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.on_flag
  (self : named.bound.Signer) (r : named.bound.Revealed)
  (request : Slice Std.U8) :
  Result (core.result.Result (named.Heard named.bound.Revealed (named.Flagged ×
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let o ← party.Revealed.owner r.inner
  let v ← named.bound.Revealed.awaits r
  let s := alloc.vec.Vec.deref v
  let b ← named.Signer.takes self o request s
  if b
  then
    let session ← party.Revealed.impl.session r.inner
    let set ← party.Revealed.impl.set r.inner
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := named.LONG_HEAD }
    let r1 ← party.bound.Signer.flag_gated self r.inner s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (inner, body) := val
      let i ← named.bound.Signer.party self
      let s2 ← lift (Array.to_slice session)
      let v1 ← named.sent named.FLAG i s2 body
      ok (core.result.Result.Ok (named.Heard.Done ({ inner, session, set },
        v1)))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (named.Heard named.bound.Revealed (named.Flagged × (alloc.vec.Vec
        Std.U8))) (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Ok (named.Heard.Back r Abort.Refused))

/-- [rime_wider::named::bound::{rime_wider::named::bound::Signer}::on_respond]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Signer.on_respond
  (self : named.bound.Signer) (f : named.Flagged) (request : Slice Std.U8) :
  Result (core.result.Result (named.Heard named.Flagged (alloc.vec.Vec Std.U8))
    Abort)
  := do
  named.Signer.on_respond self f request

/-- [rime_wider::named::bound::fit]: loop body 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.bound.fit_loop.body
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some m =>
    if first = 0#u16
    then
      let v ← Slice.index_usize values m
      let i := alloc.vec.Vec.len v
      if i != len
      then let first1 ← Slice.index_usize signers m
           ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [rime_wider::named::bound::fit]: loop 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.named.bound.fit_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => named.bound.fit_loop.body signers values len iter1
      first1)
    (iter, first)

/-- [rime_wider::named::bound::fit]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.fit
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len values
  let first ←
    named.bound.fit_loop { start := 0#usize, «end» := i } signers values len
      0#u16
  if first = 0#u16
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (Abort.Party first))

/-- [rime_wider::named::bound::uncover]: loop body 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.bound.uncover_loop.body
  (session : Array Std.U8 64#usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seed : alloc.vec.Vec Std.U8)
  (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 32#usize)) ((alloc.vec.Vec Std.U8) × (Array Std.U8
    32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seed, sum))
  | some a =>
    if a != m
    then
      let m1 ← if m < a
               then ok m
               else m - 1#usize
      let i ← 32#usize * m1
      let «at» ← 48#usize + i
      let v ← Slice.index_usize values a
      let i1 ← «at» + 32#usize
      let gate ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := «at», «end» := i1 }
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seed)
      let i2 ← Slice.index_usize signers a
      let i3 ← Slice.index_usize signers m
      let w ← labels.bound.cover session i2 i3 gate
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let s2 ← wipe.xor s s1
      let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut sum)
      let s4 ← wipe.xor s3 gate
      let sum1 := to_slice_mut_back s4
      let seed1 := deref_mut_back s2
      ok (cont (iter1, seed1, sum1))
    else ok (cont (iter1, seed, sum))

/-- [rime_wider::named::bound::uncover]: loop 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.named.bound.uncover_loop
  (iter : core.ops.range.Range Std.Usize) (session : Array Std.U8 64#usize)
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (m : Std.Usize) (seed : alloc.vec.Vec Std.U8) (sum : Array Std.U8 32#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seed1, sum1) => named.bound.uncover_loop.body session signers
      values m iter1 seed1 sum1)
    (iter, seed, sum)

/-- [rime_wider::named::bound::uncover]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.uncover
  (session : Array Std.U8 64#usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize))
  := do
  let v ← Slice.index_usize values m
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := 48#usize }
  let seed ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let sum := Array.repeat 32#usize 0#u8
  let i := Slice.len signers
  named.bound.uncover_loop { start := 0#usize, «end» := i } session signers
    values m seed sum

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::ask]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.ask
  (g : named.bound.Group) («name» : Array Std.U8 16#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  named.Session.ask g «name»

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::offered]: loop body 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.bound.Session.offered_loop.body
  (list : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some m =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) list m
    let s := alloc.vec.Vec.deref v
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
    ok (cont (iter1, body1))

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::offered]: loop 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.named.bound.Session.offered_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (body : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => named.bound.Session.offered_loop.body list iter1
      body1)
    (iter, body)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::offered]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.offered
  (g : named.bound.Group) (s : Std.U64) («name» : Array Std.U8 16#usize)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (named.bound.Session × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let i := Slice.len values
  let b ← coordinator.fills g s i
  if b
  then
    let signers ← sets.members s
    let s1 := alloc.vec.Vec.deref signers
    let s2 ← lift (Array.to_slice «name»)
    let r ← named.bodies named.bound.OFFER s1 s2 values
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s3 := alloc.vec.Vec.deref signers
      let s4 := alloc.vec.Vec.deref val
      let r1 ← named.bound.fit s3 s4 labels.bound.HANDLE
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← lift (core.num.U64.to_le_bytes s)
        let s5 ← lift (Array.to_slice a)
        let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
        let i1 := alloc.vec.Vec.len val
        let body1 ←
          named.bound.Session.offered_loop { start := 0#usize, «end» := i1 }
            val body
        let gid ← named.bound.Group.id g
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) body1 { start := 8#usize }
        let handles ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
        let a1 := Array.repeat 64#usize 0#u8
        let s7 ← lift (Array.to_slice «name»)
        let s8 := alloc.vec.Vec.deref body1
        let v ← named.headed named.COMMIT 0#u16 s7 s8
        ok (core.result.Result.Ok
          ({
             gid,
             set := s,
             signers,
             «name»,
             handles,
             inner := none,
             session := a1
           }, v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.bound.Session × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (named.bound.Session × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::committed]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.committed
  (self : named.bound.Session) (g : named.bound.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × named.bound.Session)
  := do
  let b := core.option.Option.is_some self.inner
  if b
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    let a ← named.bound.Group.id g
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.gid ()
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b1
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let i := Slice.len values
      let i1 := alloc.vec.Vec.len self.signers
      if i != i1
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let s2 := alloc.vec.Vec.deref self.signers
        let s3 ← lift (Array.to_slice self.name)
        let r ← named.bodies named.COMMIT s2 s3 values
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s4 := alloc.vec.Vec.deref val
          let r1 ← coordinator.Session.committed g self.set s4
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (), { self with inner := (some val1) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r2, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, self)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::passed]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.passed
  (self : named.bound.Session) : Result Std.U64 := do
  match self.inner with
  | none => ok 0#u64
  | some inner => coordinator.Session.impl.passed inner

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::tried]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.tried
  (self : named.bound.Session) : Result Std.U64 := do
  match self.inner with
  | none => ok 0#u64
  | some inner => coordinator.Session.impl.tried inner

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::signers]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.impl.signers
  (self : named.bound.Session) : Result (Slice Std.U16) := do
  ok (alloc.vec.Vec.deref self.signers)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::reveal]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.reveal
  (self : named.bound.Session) (g : named.bound.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    named.bound.Session)
  := do
  match self.inner with
  | none => ok (core.result.Result.Err Abort.Refused, self)
  | some inner =>
    let (r, inner1) ← coordinator.Session.reveal inner g ctx msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← group.Group.mu g ctx msg
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i := alloc.vec.Vec.len self.signers
        let i1 ← 64#usize * i
        let «end» ← 8#usize + i1
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) val { start := 8#usize, «end» }
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) val { start := «end» }
        let s2 := alloc.vec.Vec.deref self.handles
        let a ← labels.bound.session self.gid val1 self.set s s1 s2
        let s3 ← lift (Array.to_slice self.name)
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) val { start := 8#usize }
        let v ← named.headed named.REVEAL 0#u16 s3 s4
        ok (core.result.Result.Ok v,
          { self with inner := (some inner1), session := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, { self with inner := (some inner1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, { self with inner := (some inner1) })

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::revealed]: loop body 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.bound.Session.revealed_loop0.body
  (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (list : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (seeds : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8 32#usize)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seeds, sums))
  | some m =>
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref list
    let (seed, sum) ← named.bound.uncover a s s1 m
    let seeds1 ← alloc.vec.Vec.push seeds seed
    let sums1 ← alloc.vec.Vec.push sums sum
    ok (cont (iter1, seeds1, sums1))

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::revealed]: loop 0:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.named.bound.Session.revealed_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (list : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (seeds : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    32#usize)))
  := do
  loop
    (fun (iter1, seeds1, sums1) => named.bound.Session.revealed_loop0.body v a
      list iter1 seeds1 sums1)
    (iter, seeds, sums)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::revealed]: loop body 1:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.bound.Session.revealed_loop1.body
  (sums : alloc.vec.Vec (Array Std.U8 32#usize)) (all : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let request ← alloc.vec.CloneVec.clone core.clone.CloneU8 all
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) sums m
    let s ← lift (Array.to_slice a)
    let request1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s
    let out1 ← alloc.vec.Vec.push out request1
    ok (cont (iter1, out1))

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::revealed]: loop 1:
    Source: 'rime-wider/src/named/bound.rs' -/
@[rust_loop]
def _root_.rime_wider.named.bound.Session.revealed_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array Std.U8 32#usize)) (all : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => named.bound.Session.revealed_loop1.body sums all
      iter1 out1)
    (iter, out)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::revealed]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.revealed
  (self : named.bound.Session) (g : named.bound.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    named.bound.Session)
  := do
  match self.inner with
  | none => ok (core.result.Result.Err Abort.Refused, self)
  | some inner =>
    let i := Slice.len values
    let r ← coordinator.Session.expects inner g named.REVEAL i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref self.signers
      let s1 ← lift (Array.to_slice self.session)
      let r1 ← named.bodies named.REVEAL s s1 values
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 := alloc.vec.Vec.deref self.signers
        let s3 := alloc.vec.Vec.deref val
        let i1 := alloc.vec.Vec.len val
        let i2 ← i1 - 1#usize
        let i3 ← 32#usize * i2
        let i4 ← 48#usize + i3
        let r2 ← named.bound.fit s2 s3 i4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i5 := alloc.vec.Vec.len val
          let (seeds, sums) ←
            named.bound.Session.revealed_loop0
              { start := 0#usize, «end» := i5 } self.signers self.session val
              (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) (alloc.vec.Vec.new
              (Array Std.U8 32#usize))
          let s4 := alloc.vec.Vec.deref seeds
          let (r3, inner1) ← coordinator.Session.revealed inner g s4
          match r3 with
          | core.result.Result.Ok body =>
            let s5 ← lift (Array.to_slice self.session)
            let s6 := alloc.vec.Vec.deref body
            let all ← named.headed named.FLAG 0#u16 s5 s6
            let i6 := alloc.vec.Vec.len sums
            let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i6
            let i7 := alloc.vec.Vec.len sums
            let out1 ←
              named.bound.Session.revealed_loop1
                { start := 0#usize, «end» := i7 } sums all out
            ok (core.result.Result.Ok out1,
              { self with inner := (some inner1) })
          | core.result.Result.Err _ =>
            ok (core.result.Result.Err Abort.Nobody,
              { self with inner := (some inner1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
          ok (r3, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::flagged]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.flagged
  (self : named.bound.Session) (g : named.bound.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    named.bound.Session)
  := do
  match self.inner with
  | none => ok (core.result.Result.Err Abort.Refused, self)
  | some inner =>
    let i := Slice.len values
    let r ← coordinator.Session.expects inner g named.FLAG i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref self.signers
      let s1 ← lift (Array.to_slice self.session)
      let r1 ← named.bodies named.FLAG s s1 values
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 := alloc.vec.Vec.deref val
        let (r2, inner1) ← coordinator.Session.flagged inner g s2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          match val1 with
          | none =>
            ok (core.result.Result.Ok none,
              { self with inner := (some inner1) })
          | some body =>
            let s3 ← lift (Array.to_slice self.session)
            let s4 := alloc.vec.Vec.deref body
            let v ← named.headed named.RESPOND 0#u16 s3 s4
            ok (core.result.Result.Ok (some v),
              { self with inner := (some inner1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
          ok (r3, { self with inner := (some inner1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self)

/-- [rime_wider::named::bound::{rime_wider::named::bound::Session}::responded]:
    Source: 'rime-wider/src/named/bound.rs' -/
def _root_.rime_wider.named.bound.Session.responded
  (self : named.bound.Session) (g : named.bound.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    named.bound.Session)
  := do
  match self.inner with
  | none => ok (core.result.Result.Err Abort.Refused, self)
  | some inner =>
    let i := Slice.len values
    let r ← coordinator.Session.expects inner g named.RESPOND i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref self.signers
      let s1 ← lift (Array.to_slice self.session)
      let r1 ← named.bodies named.RESPOND s s1 values
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 := alloc.vec.Vec.deref val
        let (r2, inner1) ← coordinator.Session.responded inner g s2
        ok (r2, { self with inner := (some inner1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self)

end rime_wider
