-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
import Rust.ChainBoard.Ext
import Rust.ChainBoard.Funs.Board
import Rust.ChainBoard.Funs.CoreSrcCommittee
import Rust.ChainBoard.Funs.CoreSrcLib
import Rust.ChainBoard.Funs.EpochsSrcRules
import Rust.ChainBoard.Funs.Form
import Rust.ChainBoard.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : Ext]

/-- [chain_prepared::service::LISTING]
    Source: 'prepared/src/service.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.service.LISTING : Result Std.Usize := chain_core.KEY + varve.wire.CAPSULE

/-- [chain_prepared::service::identity]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.identity
  (seed : Array Std.U8 32#usize) :
  Result (varve.setup.Identity × bytes.bytes.Bytes)
  := do
  let a ← hash.signing seed
  let signing ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ← hash.secret seed
  let secret ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      signing
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      secret
  let o ← varve.setup.Identity.new a2 a3
  let (identity, listing) ←
    core.option.Option.expect o (Rust.toStr "key generation ends")
  let s := alloc.vec.Vec.deref listing.encapsulation
  let bytes1 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listing.verifying s
  let b ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from bytes1
  ok (identity, b)

/-- [chain_prepared::service::listing_valid]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.listing_valid (extra : Slice Std.U8) : Result Bool := do
  let i := Slice.len extra
  let i1 ← service.LISTING
  if i = i1
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) extra
        { start := chain_core.KEY }
    let b ← varve.ext.kem_key_valid s
    if b
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) extra
          { «end» := chain_core.KEY }
      let o ← varve.ext.lasting_key s1
      ok (core.option.Option.is_some o)
    else ok false
  else ok false

/-- [chain_prepared::service::split]: loop body 0:
    Source: 'prepared/src/service.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.service.split_loop.body
  (listings : Slice bytes.bytes.Bytes) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec varve.setup.Listing) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    varve.setup.Listing) × Bool) ((alloc.vec.Vec varve.setup.Listing) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, whole))
  | some i =>
    let b ← Slice.index_usize listings i
    let bytes1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    let whole1 : Bool ←
      if whole
      then let i1 := Slice.len bytes1
           ok (i1 >= chain_core.KEY)
      else ok false
    if whole1
    then
      let verifying ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1
          { «end» := chain_core.KEY }
      let encapsulation ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
          { start := chain_core.KEY }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 verifying
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 encapsulation
      let out1 ←
        alloc.vec.Vec.push out ({ verifying := v, encapsulation := v1 } :
          varve.setup.Listing)
      ok (cont (iter1, out1, true))
    else ok (cont (iter1, out, false))

/-- [chain_prepared::service::split]: loop 0:
    Source: 'prepared/src/service.rs' -/
@[rust_loop]
def _root_.chain_prepared.service.split_loop
  (iter : core.ops.range.Range Std.Usize) (listings : Slice bytes.bytes.Bytes)
  (out : alloc.vec.Vec varve.setup.Listing) (whole : Bool) :
  Result ((alloc.vec.Vec varve.setup.Listing) × Bool)
  := do
  loop
    (fun (iter1, out1, whole1) => service.split_loop.body listings iter1 out1
      whole1)
    (iter, out, whole)

/-- [chain_prepared::service::split]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.split
  (listings : Slice bytes.bytes.Bytes) :
  Result (Option (alloc.vec.Vec varve.setup.Listing))
  := do
  let i := Slice.len listings
  let (out, whole) ←
    service.split_loop { start := 0#usize, «end» := i } listings
      (alloc.vec.Vec.new varve.setup.Listing) true
  if whole
  then ok (some out)
  else ok none

/-- [chain_prepared::service::setup]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.setup
  (plan : varve.setup.Plan) (domain : Array Std.U8 48#usize) (epoch : Std.U64)
  (listings : Slice bytes.bytes.Bytes) :
  Result (Option varve.setup.Setup)
  := do
  let «name» := Array.repeat 32#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) «name»
      { «end» := 16#usize }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) domain
      { «end» := 16#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let name1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) name1
      { start := 16#usize, «end» := 24#usize }
  let a ← lift (core.num.U64.to_be_bytes epoch)
  let s4 ← lift (Array.to_slice a)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let name2 := index_mut_back1 s5
  let o ← service.split listings
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s6 := alloc.vec.Vec.deref val
    varve.setup.Setup.new name2 plan s6
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      varve.setup.Setup residual

/-- [chain_prepared::service::largest]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.largest
  (plan : varve.setup.Plan) (n : Std.Usize) : Result Std.Usize := do
  let f ← chain_core.committee.faults n
  let i ← varve.setup.WIDTH * n
  let i1 ← varve.setup.Plan.rows plan
  let i2 ← i * i1
  let i3 ← varve.setup.Plan.pairs_len plan
  let i4 ← i3 * f
  let i5 ← 2#usize * f
  let i6 ← i5 + 1#usize
  let i7 ← i4 * i6
  let entries ← i2 + i7
  let i8 ← varve.field.packed_len entries
  let i9 ← varve.setup.Plan.rows plan
  let i10 ← i8 + i9
  let i11 ← 2#usize * f
  let i12 ← i11 + 1#usize
  let i13 ← f * i12
  let i14 ← 5#usize * n
  let i15 ← i13 + i14
  let i16 ← varve.wire.CAPSULE * i15
  i10 + i16

/-- [chain_prepared::service::opens]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.opens
  (params : chain_epochs.rules.Params) (height : Std.U64) : Result Bool := do
  let i ← chain_epochs.rules.Params.room params height
  if i > 0#usize
  then
    let i1 ← height + 1#u64
    let i2 ← chain_epochs.rules.Params.room params i1
    ok (i2 = 0#usize)
  else ok false

/-- [chain_prepared::service::max_record]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.max_record
  (members : Std.Usize) (room : Std.Usize) : Result Std.Usize := do
  let i ← board.max_entry members
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize room i
  1024#usize + i1

/-- [chain_prepared::service::record]:
    Source: 'prepared/src/service.rs' -/
def _root_.chain_prepared.service.record
  (payload : bytes.bytes.Bytes) : Result (Option board.Record) := do
  form.Record.from_head payload

end chain_prepared
