-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLiveLink.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::link::HEAD]
    Source: 'all-live/src/link.rs' -/
@[global_simps, irreducible] def _root_.all_live.link.HEAD : Std.Usize := 32#usize

/-- [all_live::link::REPLY]
    Source: 'all-live/src/link.rs' -/
@[global_simps, irreducible] def _root_.all_live.link.REPLY : Std.Usize := 64#usize

/-- [all_live::link::STACK]
    Source: 'all-live/src/link.rs' -/
@[global_simps, irreducible]
def _root_.all_live.link.STACK : Result Std.Usize := 1#usize <<< 18#i32

/-- [all_live::link::COMMIT]
    Source: 'all-live/src/link.rs' -/
@[global_simps, irreducible] def _root_.all_live.link.COMMIT : Std.U8 := 0#u8

/-- [all_live::link::REVEAL]
    Source: 'all-live/src/link.rs' -/
@[global_simps, irreducible] def _root_.all_live.link.REVEAL : Std.U8 := 1#u8

/-- [all_live::link::FLAG]
    Source: 'all-live/src/link.rs' -/
@[global_simps, irreducible] def _root_.all_live.link.FLAG : Std.U8 := 2#u8

/-- [all_live::link::RESPOND]
    Source: 'all-live/src/link.rs' -/
@[global_simps, irreducible] def _root_.all_live.link.RESPOND : Std.U8 := 3#u8

/-- [all_live::link::reply_head]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.reply_head
  («name» : Array Std.U8 64#usize) (i : Std.U16) (step : Std.U8)
  (asked : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        114#u8, 101#u8, 112#u8, 108#u8, 121#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice «name»)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes i)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ step ]))
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let x4 ← mldsa.keccak.Xof.with x3 asked
  mldsa.keccak.Xof.digest64 x4

/-- [all_live::link::record_tag]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.record_tag
  (lasting : Slice Std.U8) (i : Std.U16) (gid : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        114#u8, 101#u8, 99#u8, 111#u8, 114#u8, 100#u8, 45#u8, 116#u8, 97#u8,
        103#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x lasting
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let s2 ← lift (Array.to_slice gid)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  mldsa.keccak.Xof.digest32 x3

/-- [all_live::link::asking]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.asking
  (session : Array Std.U8 64#usize) (step : Std.U8) :
  Result (Slice Std.U8)
  := do
  let i ← step - link.REVEAL
  let i1 ← lift (UScalar.cast .Usize i)
  let «at» ← 16#usize * i1
  let i2 ← «at» + link.HEAD
  core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) session
    { start := «at», «end» := i2 }

/-- [all_live::link::joined]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.joined
  (head : Slice Std.U8) (body : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len head
  let i1 := Slice.len body
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out head
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 body

/-- [all_live::link::begins]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.begins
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

/-- [all_live::link::{all_live::group::Group}::id]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Group.id (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.gid

/-- [all_live::link::deal_body]: loop body 0:
    Source: 'all-live/src/link.rs' -/
@[rust_loop_body]
def _root_.all_live.link.deal_body_loop.body
  (gid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (named : wipe.Wiped (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (wipe.Wiped (Array Std.U8 64#usize)))
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parcels)
  | some j =>
    let i ← lift (UScalar.cast .U16 j)
    let i1 ← i + 1#u16
    let w ← hash.deal named 2#u8 i1 i1 32#usize
    let s := alloc.vec.Vec.deref w
    let tag ← link.record_tag s i1 gid
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) parcels j
    let a ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) tag
    let s1 ← lift (Array.to_slice a)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    let parcels1 := index_mut_back v1
    ok (cont (iter1, parcels1, named))

/-- [all_live::link::deal_body]: loop 0:
    Source: 'all-live/src/link.rs' -/
@[rust_loop]
def _root_.all_live.link.deal_body_loop
  (iter : core.ops.range.Range Std.Usize)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (named : wipe.Wiped (Array Std.U8 64#usize)) (gid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parcels1, named1) => link.deal_body_loop.body gid iter1
      parcels1 named1)
    (iter, parcels, named)

/-- [all_live::link::deal_body]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.deal_body
  (row : params.Row) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let r ← dealer.deal row keys seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (record, parcels) := val
    let a ← params.Row.name row
    let named ← hash.dealing seed a keys
    let s := alloc.vec.Vec.deref record
    let gid ← hash.group s
    let i := alloc.vec.Vec.len parcels
    let parcels1 ←
      link.deal_body_loop { start := 0#usize, «end» := i } parcels named gid
    ok (core.result.Result.Ok (record, parcels1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

/-- [all_live::link::deal]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.deal
  (row : params.Row) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  link.deal_body row keys seed

/-- [all_live::link::{all_live::party::Revealed}::head]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Revealed.head (self : party.Revealed) : Result (Slice Std.U8) := do
  link.asking self.session link.FLAG

/-- [all_live::link::{all_live::link::Flagged}::head]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Flagged.head (self : link.Flagged) : Result (Slice Std.U8) := do
  link.asking self.session link.RESPOND

/-- [all_live::link::{all_live::link::Signer}::load_body]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.load_body
  (seed : Array Std.U8 64#usize) (i : Std.U16) (record : Slice Std.U8)
  (parcel : Slice Std.U8) :
  Result (core.result.Result link.Signer Abort)
  := do
  let i1 := Slice.len parcel
  let «end» ← lift (core.num.Usize.saturating_sub i1 link.HEAD)
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) parcel { «end» }
  let r ← party.Signer.load seed i record s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← party.Signer.key val i
    let g ← party.Signer.group val
    let a ← link.record_tag s1 i g.gid
    let s2 ← lift (Array.to_slice a)
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parcel
        { start := «end» }
    let b ← wipe.same s2 s3
    if b
    then ok (core.result.Result.Ok { inner := val })
    else ok (core.result.Result.Err Abort.Coordinator)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      link.Signer (core.convert.FromSame Abort) residual

/-- [all_live::link::{all_live::link::Signer}::load]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.load
  (seed : Array Std.U8 64#usize) (i : Std.U16) (record : Slice Std.U8)
  (parcel : Slice Std.U8) :
  Result (core.result.Result link.Signer Abort)
  := do
  link.Signer.load_body seed i record parcel

/-- [all_live::link::{all_live::link::Signer}::group]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.group (self : link.Signer) : Result group.Group := do
  party.Signer.group self.inner

/-- [all_live::link::{all_live::link::Signer}::party]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.party (self : link.Signer) : Result Std.U16 := do
  ok self.inner.i

/-- [all_live::link::{all_live::link::Signer}::commit]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.commit
  (self : link.Signer) (request : Slice Std.U8) (fresh : Array Std.U8 48#usize)
  :
  Result (core.result.Result (party.Committed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len request
  if i != link.HEAD
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let r ← party.Signer.commit self.inner fresh
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (c, value) := val
      let g ← link.Signer.group self
      let a ← link.reply_head g.gid self.inner.i link.COMMIT request
      let s ← lift (Array.to_slice a)
      let s1 := alloc.vec.Vec.deref value
      let out ← link.joined s s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) value
      ok (core.result.Result.Ok (c, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Committed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual

/-- [all_live::link::{all_live::link::Signer}::reveal]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.reveal
  (self : link.Signer) (c : party.Committed) (request : Slice Std.U8)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (party.Revealed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len request
  if i < link.HEAD
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := link.HEAD }
    let r ← party.Signer.reveal self.inner c s ctx msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, seed) := val
      let s1 ← link.asking r1.session link.REVEAL
      let b ← link.begins request s1
      let out ←
        if b
        then
          do
          let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let a ← link.reply_head r1.session self.inner.i link.REVEAL s2
          let s3 ← lift (Array.to_slice a)
          let s4 := alloc.vec.Vec.deref seed
          let v ← link.joined s3 s4
          ok (core.result.Result.Ok v)
        else ok (core.result.Result.Err Abort.Refused)
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) seed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch out
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (r1, val1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual

/-- [all_live::link::{all_live::link::Signer}::flag]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.flag
  (self : link.Signer) (r : party.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result (link.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s ← link.asking r.session link.FLAG
  let b ← link.begins request s
  if b
  then
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := link.HEAD }
    let r1 ← party.Signer.flag self.inner r s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (inner, bits) := val
      let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let a ← link.reply_head r.session self.inner.i link.FLAG s2
      let s3 ← lift (Array.to_slice a)
      let s4 := alloc.vec.Vec.deref bits
      let out ← link.joined s3 s4
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) bits
      ok (core.result.Result.Ok ({ inner, session := r.session }, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (link.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  else ok (core.result.Result.Err Abort.Refused)

/-- [all_live::link::{all_live::link::Signer}::respond]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Signer.respond
  (self : link.Signer) (f : link.Flagged) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s ← link.asking f.session link.RESPOND
  let b ← link.begins request s
  if b
  then
    let list ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := link.HEAD }
    let r ← party.Signer.respond self.inner f.inner list
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← link.reply_head f.session self.inner.i link.RESPOND list
      let s1 ← lift (Array.to_slice a)
      let s2 := alloc.vec.Vec.deref val
      let out ← link.joined s1 s2
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) val
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Refused)

/-- [all_live::link::bodies]: loop body 0:
    Source: 'all-live/src/link.rs' -/
@[rust_loop_body]
def _root_.all_live.link.bodies_loop.body
  («name» : Array Std.U8 64#usize) (step : Std.U8) (asked : Slice Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some j =>
    let v ← Slice.index_usize values j
    let s := alloc.vec.Vec.deref v
    let i ← lift (UScalar.cast .U16 j)
    let i1 ← i + 1#u16
    let a ← link.reply_head «name» i1 step asked
    let s1 ← lift (Array.to_slice a)
    let b ← link.begins s s1
    if b
    then
      let v1 ← Slice.index_usize values j
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v1 { start := link.REPLY }
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let out1 ← alloc.vec.Vec.push out v2
      ok (cont (iter1, out1))
    else ok (done (core.result.Result.Err Abort.Nobody))

/-- [all_live::link::bodies]: loop 0:
    Source: 'all-live/src/link.rs' -/
@[rust_loop]
def _root_.all_live.link.bodies_loop
  (iter : core.ops.range.Range Std.Usize) («name» : Array Std.U8 64#usize)
  (step : Std.U8) (asked : Slice Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  loop
    (fun (iter1, out1) => link.bodies_loop.body «name» step asked values iter1
      out1)
    (iter, out)

/-- [all_live::link::bodies]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.bodies
  («name» : Array Std.U8 64#usize) (step : Std.U8) (asked : Slice Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len values
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len values
  link.bodies_loop { start := 0#usize, «end» := i1 } «name» step asked values
    out

/-- [all_live::link::{all_live::link::Session}::commits]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.commits
  (g : group.Group) (request : Array Std.U8 32#usize) (j : Std.U16)
  (value : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice request)
  let a ← link.reply_head g.gid j link.COMMIT s
  let s1 ← lift (Array.to_slice a)
  link.begins value s1

/-- [all_live::link::{all_live::link::Session}::committed]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.committed
  (g : group.Group) (request : Array Std.U8 32#usize)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result link.Session Abort)
  := do
  let i := Slice.len values
  let i1 ← params.Row.parties g.row
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let s ← lift (Array.to_slice request)
    let r ← link.bodies g.gid link.COMMIT s values
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let r1 ← coordinator.Session.committed g s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a := Array.repeat 64#usize 0#u8
        ok (core.result.Result.Ok
          {
            inner := val1,
            session := a,
            step := link.COMMIT,
            list := (alloc.vec.Vec.new Std.U8)
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Session (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Session (core.convert.FromSame Abort) residual

/-- [all_live::link::{all_live::link::Session}::passed]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.passed (self : link.Session) : Result Std.U64 := do
  coordinator.Session.impl.passed self.inner

/-- [all_live::link::{all_live::link::Session}::answers]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.answers
  (self : link.Session) (j : Std.U16) (value : Slice Std.U8) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.list
  let a ← link.reply_head self.session j self.step s
  let s1 ← lift (Array.to_slice a)
  link.begins value s1

/-- [all_live::link::{all_live::link::Session}::replies]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.replies
  (self : link.Session) (g : group.Group) (step : Std.U8)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← step + 1#u8
  let i1 := Slice.len values
  let r ← coordinator.Session.ready self.inner g i i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.list
    link.bodies self.session step s values
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [all_live::link::{all_live::link::Session}::reveal]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.reveal
  (self : link.Session) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × link.Session)
  := do
  let (r, s) ← coordinator.Session.reveal self.inner g ctx msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref s.digests
    let s2 := alloc.vec.Vec.deref s.sum
    let a ← hash.session g.gid s.mu s1 s2
    let s3 ← link.asking a link.REVEAL
    let s4 := alloc.vec.Vec.deref val
    let v ← link.joined s3 s4
    ok (core.result.Result.Ok v,
      { self with inner := s, session := a, step := link.REVEAL })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with inner := s })

/-- [all_live::link::{all_live::link::Session}::revealed]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.revealed
  (self : link.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × link.Session)
  := do
  let r ← link.Session.replies self g link.REVEAL values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let (r1, s1) ← coordinator.Session.revealed self.inner g s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 ← link.asking self.session link.FLAG
      let s3 := alloc.vec.Vec.deref val1
      let v ← link.joined s2 s3
      ok (core.result.Result.Ok v,
        { self with inner := s1, step := link.FLAG })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, { self with inner := s1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [all_live::link::{all_live::link::Session}::flagged]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.flagged
  (self : link.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    link.Session)
  := do
  let r ← link.Session.replies self g link.FLAG values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let (r1, s1) ← coordinator.Session.flagged self.inner g s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        ok (core.result.Result.Ok none,
          { self with inner := s1, step := link.RESPOND })
      | some list =>
        let s2 ← link.asking self.session link.RESPOND
        let s3 := alloc.vec.Vec.deref list
        let v ← link.joined s2 s3
        ok (core.result.Result.Ok (some v),
          { self with inner := s1, step := link.RESPOND, list })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, { self with inner := s1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [all_live::link::{all_live::link::Session}::responded]:
    Source: 'all-live/src/link.rs' -/
def _root_.all_live.link.Session.responded
  (self : link.Session) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    link.Session)
  := do
  let r ← link.Session.replies self g link.RESPOND values
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let (r1, s1) ← coordinator.Session.responded self.inner g s
    ok (r1, { self with inner := s1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, self)

end all_live
