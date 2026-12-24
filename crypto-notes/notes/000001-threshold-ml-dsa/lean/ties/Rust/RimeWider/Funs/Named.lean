-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Coordinator
import Rust.RimeWider.Funs.CoreSrcSliceCmp
import Rust.RimeWider.Funs.Group
import Rust.RimeWider.Funs.Keygen
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Party
import Rust.RimeWider.Funs.Sets
import Rust.RimeWider.Funs.Wipe
import Rust.RimeWider.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::named::HEAD]
    Source: 'rime-wider/src/named.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.HEAD : Std.Usize := 19#usize

/-- [rime_wider::named::LONG_HEAD]
    Source: 'rime-wider/src/named.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.LONG_HEAD : Std.Usize := 67#usize

/-- [rime_wider::named::COMMIT]
    Source: 'rime-wider/src/named.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.COMMIT : Std.U8 := 1#u8

/-- [rime_wider::named::REVEAL]
    Source: 'rime-wider/src/named.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.REVEAL : Std.U8 := 2#u8

/-- [rime_wider::named::FLAG]
    Source: 'rime-wider/src/named.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.FLAG : Std.U8 := 3#u8

/-- [rime_wider::named::RESPOND]
    Source: 'rime-wider/src/named.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.named.RESPOND : Std.U8 := 4#u8

/-- [rime_wider::named::head]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.head
  (step : Std.U8) («from» : Std.U16) («name» : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) step
  let a ← lift (core.num.U16.to_le_bytes «from»)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 «name»

/-- [rime_wider::named::headed]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.headed
  (step : Std.U8) («from» : Std.U16) («name» : Slice Std.U8)
  (body : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← named.head step «from» «name»
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out body

/-- [rime_wider::named::sent]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.sent
  (step : Std.U8) («from» : Std.U16) («name» : Slice Std.U8)
  (body : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) body
  let s := alloc.vec.Vec.deref w
  named.headed step «from» «name» s

/-- [rime_wider::named::begins]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.begins
  (message : Slice Std.U8) (head : Slice Std.U8) : Result Bool := do
  let i := Slice.len message
  let i1 := Slice.len head
  if i >= i1
  then
    let i2 := Slice.len head
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := i2 }
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
        Std.U8) head ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  else ok false

/-- [rime_wider::named::lists]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.lists
  (request : Slice Std.U8) (count : Std.Usize) (party1 : Std.U16)
  (digest : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len request
  let i1 ← named.HEAD + 8#usize
  let i2 ← 64#usize * count
  let i3 ← i1 + i2
  if i < i3
  then ok false
  else
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i4 ← named.HEAD + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) request { start := named.HEAD, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let s3 ← lift (core.num.U64.from_le_bytes word1)
    let place ← sets.place s3 party1
    let b ← sets.has s3 party1
    if b
    then
      if place >= count
      then ok false
      else
        let i5 ← named.HEAD + 8#usize
        let i6 ← 64#usize * place
        let «at» ← i5 + i6
        let i7 ← «at» + 64#usize
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
            { start := «at», «end» := i7 }
        let s5 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) digest ()
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s4 s5
    else ok false

/-- [rime_wider::named::{rime_wider::named::Committed}::awaits]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Committed.awaits
  (self : named.Committed) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.name)
  named.head named.REVEAL 0#u16 s

/-- [rime_wider::named::{rime_wider::named::Revealed}::awaits]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Revealed.awaits
  (self : named.Revealed) : Result (alloc.vec.Vec Std.U8) := do
  let a ← party.Revealed.impl.session self.inner
  let s ← lift (Array.to_slice a)
  named.head named.FLAG 0#u16 s

/-- [rime_wider::named::{rime_wider::named::Flagged}::awaits]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Flagged.awaits
  (self : named.Flagged) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.session)
  named.head named.RESPOND 0#u16 s

/-- [rime_wider::named::{rime_wider::party::Signer}::takes]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Signer.takes
  (self : party.Signer) (owner : party.Owner) (request : Slice Std.U8)
  (head : Slice Std.U8) :
  Result Bool
  := do
  let r ← party.Signer.owns self owner
  let b ← core.result.Result.is_ok r
  if b
  then named.begins request head
  else ok false

/-- [rime_wider::named::{rime_wider::party::Signer}::on_commit]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Signer.on_commit
  (self : party.Signer) (request : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (named.Committed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len request
  if i != 32#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
        { «end» := 16#usize }
    let g ← party.Signer.group self
    let a ← group.Group.id g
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
      let r ← party.Signer.commit self fresh
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (inner, body) := val
        let name1 := to_slice_mut_back s4
        let i1 ← party.Signer.party self
        let s5 ← lift (Array.to_slice name1)
        let v ← named.sent named.COMMIT i1 s5 body
        ok (core.result.Result.Ok ({ inner, «name» := name1 }, v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.Committed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual

/-- [rime_wider::named::{rime_wider::party::Signer}::on_reveal]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Signer.on_reveal
  (self : party.Signer) (c : named.Committed) (request : Slice Std.U8)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (named.Heard named.Committed (named.Revealed ×
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let o ← party.Committed.impl.owner c.inner
  let v ← named.Committed.awaits c
  let s := alloc.vec.Vec.deref v
  let b ← named.Signer.takes self o request s
  if b
  then
    let g ← party.Signer.group self
    let r ← group.Group.impl.row g
    let i ← params.Row.signers r
    let i1 ← party.Signer.party self
    let a ← party.Committed.impl.digest c.inner
    let b1 ← named.lists request i i1 a
    if b1
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := named.HEAD }
      let r1 ← party.Signer.reveal self c.inner s1 ctx msg
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (inner, body) := val
        let i2 ← party.Signer.party self
        let a1 ← party.Revealed.impl.session inner
        let s2 ← lift (Array.to_slice a1)
        let out ← named.sent named.REVEAL i2 s2 body
        ok (core.result.Result.Ok (named.Heard.Done ({ inner }, out)))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.Heard named.Committed (named.Revealed × (alloc.vec.Vec
          Std.U8))) (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Ok (named.Heard.Back c Abort.Refused))
  else ok (core.result.Result.Ok (named.Heard.Back c Abort.Refused))

/-- [rime_wider::named::{rime_wider::party::Signer}::on_flag]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Signer.on_flag
  (self : party.Signer) (r : named.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result (named.Heard named.Revealed (named.Flagged ×
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let o ← party.Revealed.owner r.inner
  let v ← named.Revealed.awaits r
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
    let r1 ← party.Signer.flag self r.inner s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (inner, body) := val
      let i ← party.Signer.party self
      let s2 ← lift (Array.to_slice session)
      let v1 ← named.sent named.FLAG i s2 body
      ok (core.result.Result.Ok (named.Heard.Done ({ inner, session, set },
        v1)))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (named.Heard named.Revealed (named.Flagged × (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Ok (named.Heard.Back r Abort.Refused))

/-- [rime_wider::named::{rime_wider::party::Signer}::on_respond]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Signer.on_respond
  (self : party.Signer) (f : named.Flagged) (request : Slice Std.U8) :
  Result (core.result.Result (named.Heard named.Flagged (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let o ← party.Flagged.impl.owner f.inner
  let v ← named.Flagged.awaits f
  let s := alloc.vec.Vec.deref v
  let b ← named.Signer.takes self o request s
  if b
  then
    let b1 ← party.Signer.serves self f.set
    if b1
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := named.LONG_HEAD }
      let r ← party.Signer.respond self f.inner s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← party.Signer.party self
        let s2 ← lift (Array.to_slice f.session)
        let v1 ← named.sent named.RESPOND i s2 val
        ok (core.result.Result.Ok (named.Heard.Done v1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (named.Heard named.Flagged (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Ok (named.Heard.Back f Abort.Refused))

/-- [rime_wider::named::{rime_wider::keygen::KeyGen}::on_reply]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.KeyGen.on_reply
  (self : keygen.KeyGen) (request : Slice Std.U8) :
  Result (core.result.Result (named.Heard keygen.KeyGen keygen.Next) Abort)
  := do
  let r ← keygen.KeyGen.fits self request
  match r with
  | core.result.Result.Ok _ =>
    let r1 ← keygen.KeyGen.reply self request
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (named.Heard.Done val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (named.Heard keygen.KeyGen keygen.Next) (core.convert.FromSame Abort)
        residual
  | core.result.Result.Err why =>
    ok (core.result.Result.Ok (named.Heard.Back self why))

/-- [rime_wider::named::all_begin]: loop body 0:
    Source: 'rime-wider/src/named.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.all_begin_loop.body
  (step : Std.U8) (signers : Slice Std.U16) («name» : Slice Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let i ← Slice.index_usize signers m
    let v1 ← named.head step i «name»
    let s1 := alloc.vec.Vec.deref v1
    let b ← named.begins s s1
    ok (cont (iter1, all && b))

/-- [rime_wider::named::all_begin]: loop 0:
    Source: 'rime-wider/src/named.rs' -/
@[rust_loop]
def _root_.rime_wider.named.all_begin_loop
  (iter : core.ops.range.Range Std.Usize) (step : Std.U8)
  (signers : Slice Std.U16) («name» : Slice Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => named.all_begin_loop.body step signers «name» values
      iter1 all1)
    (iter, all)

/-- [rime_wider::named::all_begin]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.all_begin
  (step : Std.U8) (signers : Slice Std.U16) («name» : Slice Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len values
  named.all_begin_loop { start := 0#usize, «end» := i } step signers «name»
    values true

/-- [rime_wider::named::bare]: loop body 0:
    Source: 'rime-wider/src/named.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.bare_loop.body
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
      if i = len
      then let first1 ← Slice.index_usize signers m
           ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [rime_wider::named::bare]: loop 0:
    Source: 'rime-wider/src/named.rs' -/
@[rust_loop]
def _root_.rime_wider.named.bare_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => named.bare_loop.body signers values len iter1
      first1)
    (iter, first)

/-- [rime_wider::named::bare]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.bare
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) :
  Result Std.U16
  := do
  let i := Slice.len values
  named.bare_loop { start := 0#usize, «end» := i } signers values len 0#u16

/-- [rime_wider::named::bodies]: loop body 0:
    Source: 'rime-wider/src/named.rs' -/
@[rust_loop_body]
def _root_.rime_wider.named.bodies_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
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
    let v ← Slice.index_usize values m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := len }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [rime_wider::named::bodies]: loop 0:
    Source: 'rime-wider/src/named.rs' -/
@[rust_loop]
def _root_.rime_wider.named.bodies_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => named.bodies_loop.body values len iter1 out1)
    (iter, out)

/-- [rime_wider::named::bodies]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.bodies
  (step : Std.U8) (signers : Slice Std.U16) («name» : Slice Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← named.all_begin step signers «name» values
  if b
  then
    let i := Slice.len «name»
    let len ← 3#usize + i
    let first ← named.bare signers values len
    if first != 0#u16
    then ok (core.result.Result.Err (Abort.Party first))
    else
      let i1 := Slice.len values
      let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i1
      let i2 := Slice.len values
      let out1 ←
        named.bodies_loop { start := 0#usize, «end» := i2 } values len out
      ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::named::{rime_wider::named::Session}::ask]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.ask
  (g : group.Group) («name» : Array Std.U8 16#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← group.Group.id g
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := 16#usize }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice «name»)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [rime_wider::named::{rime_wider::named::Session}::committed]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.committed
  (g : group.Group) (s : Std.U64) («name» : Array Std.U8 16#usize)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result named.Session Abort)
  := do
  let signers ← sets.members s
  let i := Slice.len values
  let b ← coordinator.fills g s i
  if b
  then
    let s1 := alloc.vec.Vec.deref signers
    let s2 ← lift (Array.to_slice «name»)
    let r ← named.bodies named.COMMIT s1 s2 values
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s3 := alloc.vec.Vec.deref val
      let r1 ← coordinator.Session.committed g s s3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a := Array.repeat 64#usize 0#u8
        ok (core.result.Result.Ok { inner := val1, «name», session := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          named.Session (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        named.Session (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::named::{rime_wider::named::Session}::passed]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.passed (self : named.Session) : Result Std.U64 := do
  coordinator.Session.impl.passed self.inner

/-- [rime_wider::named::{rime_wider::named::Session}::tried]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.tried (self : named.Session) : Result Std.U64 := do
  coordinator.Session.impl.tried self.inner

/-- [rime_wider::named::{rime_wider::named::Session}::signers]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.signers (self : named.Session) : Result (Slice Std.U16) := do
  coordinator.Session.impl.signers self.inner

/-- [rime_wider::named::{rime_wider::named::Session}::reveal]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.reveal
  (self : named.Session) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × named.Session)
  := do
  let (r, s) ← coordinator.Session.reveal self.inner g ctx msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← coordinator.Session.session s
    let s1 ← lift (Array.to_slice self.name)
    let s2 := alloc.vec.Vec.deref val
    let v ← named.headed named.REVEAL 0#u16 s1 s2
    ok (core.result.Result.Ok v, { self with inner := s, session := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with inner := s })

/-- [rime_wider::named::{rime_wider::named::Session}::revealed]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.revealed
  (self : named.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × named.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.expects self.inner g named.REVEAL i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← coordinator.Session.impl.signers self.inner
    let s1 ← lift (Array.to_slice self.session)
    let r1 ← named.bodies named.REVEAL s s1 values
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let (r2, s3) ← coordinator.Session.revealed self.inner g s2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s4 ← lift (Array.to_slice self.session)
        let s5 := alloc.vec.Vec.deref val1
        let v ← named.headed named.FLAG 0#u16 s4 s5
        ok (core.result.Result.Ok v, { self with inner := s3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, { self with inner := s3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_wider::named::{rime_wider::named::Session}::flagged]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.flagged
  (self : named.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    named.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.expects self.inner g named.FLAG i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← coordinator.Session.impl.signers self.inner
    let s1 ← lift (Array.to_slice self.session)
    let r1 ← named.bodies named.FLAG s s1 values
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let (r2, s3) ← coordinator.Session.flagged self.inner g s2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none => ok (core.result.Result.Ok none, { self with inner := s3 })
        | some body =>
          let s4 ← lift (Array.to_slice self.session)
          let s5 := alloc.vec.Vec.deref body
          let v ← named.headed named.RESPOND 0#u16 s4 s5
          ok (core.result.Result.Ok (some v), { self with inner := s3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r3, { self with inner := s3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_wider::named::{rime_wider::named::Session}::responded]:
    Source: 'rime-wider/src/named.rs' -/
def _root_.rime_wider.named.Session.responded
  (self : named.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    named.Session)
  := do
  let i := Slice.len values
  let r ← coordinator.Session.expects self.inner g named.RESPOND i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← coordinator.Session.impl.signers self.inner
    let s1 ← lift (Array.to_slice self.session)
    let r1 ← named.bodies named.RESPOND s s1 values
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let (r2, s3) ← coordinator.Session.responded self.inner g s2
      ok (r2, { self with inner := s3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

end rime_wider
