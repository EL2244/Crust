-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSpot.Types
import Rust.SeedEngineSpot.Funs.CoreSrcSliceCmp
import Rust.SeedEngineSpot.Funs.FirmClaims
import Rust.SeedEngineSpot.Funs.FirmFit
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::bytes]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.bytes (self : firm.spot.Spot) : Result Std.Usize := do
  let i := read_discriminant self.class
  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 ←
    Array.index_usize
      (Array.make 4#usize [ 1#usize, 23#usize, 10#usize, 16#usize ]) i1
  wire.bytes self.count i2

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::encode]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.encode
  (self : firm.spot.Spot) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.rid)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← lift (core.num.U32.to_le_bytes self.set)
  let s1 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i := read_discriminant self.class
  let i1 ← lift (IScalar.hcast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let i2 ← lift (UScalar.cast .U16 self.round)
  let a1 ← lift (core.num.U16.to_le_bytes i2)
  let s2 ← lift (Array.to_slice a1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 ← lift (Array.to_slice self.view)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let i3 ← lift (UScalar.cast .U32 self.first)
  let a2 ← lift (core.num.U32.to_le_bytes i3)
  let s4 ← lift (Array.to_slice a2)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s4
  let i4 ← lift (UScalar.cast .U32 self.count)
  let a3 ← lift (core.num.U32.to_le_bytes i4)
  let s5 ← lift (Array.to_slice a3)
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s5
  let i5 ← lift (UScalar.cast .U32 self.step)
  let a4 ← lift (core.num.U32.to_le_bytes i5)
  let s6 ← lift (Array.to_slice a4)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s6

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::digest]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.digest
  (self : firm.spot.Spot) (setup1 : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice setup1)
  let v ← firm.spot.Spot.encode self
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hash.digest (Rust.toStr "seed-engine/firm-spot") s2

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::holds]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.holds
  (self : firm.spot.Spot) (roster : firm.claims.Roster)
  (setup1 : Array Std.U8 64#usize) (claim : firm.spot.Signed) :
  Result Bool
  := do
  if claim.by < 32#usize
  then
    let i ← self.set >>> claim.by
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 := alloc.vec.Vec.len claim.values
      let i3 ← firm.spot.Spot.bytes self
      if i2 = i3
      then
        let a ← firm.spot.Spot.digest self setup1
        let s := alloc.vec.Vec.deref claim.values
        let s1 := alloc.vec.Vec.deref claim.signature
        firm.claims.Roster.holds roster firm.claims.Tag.Claim claim.by a s s1
      else ok false
    else ok false
  else ok false

/-- [seed_engine::firm::spot::number]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.number
  (b : Slice Std.U8) («at» : Std.Usize) : Result Std.Usize := do
  let i ← Slice.index_usize b «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize b i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize b i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize b i5
  let i7 ←
    lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))
  ok (UScalar.cast .Usize i7)

/-- [seed_engine::firm::spot::MOST]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.spot.MOST : Std.Usize := 256#usize

/-- [seed_engine::firm::spot::BYTES]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.spot.BYTES : Std.Usize := 147#usize

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::decode]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.decode
  (terms1 : keys.Terms) (b : Slice Std.U8) :
  Result (core.result.Result firm.spot.Spot Abort)
  := do
  let i := Slice.len b
  if i != firm.spot.BYTES
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 68#usize
    if i1 > 3#u8
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let rid := Array.repeat 64#usize 0#u8
      let view := Array.repeat 64#usize 0#u8
      let i2 ← firm.spot.number b 64#usize
      let set ← lift (UScalar.cast .U32 i2)
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rid)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
          { «end» := 64#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut view)
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 71#usize, «end» := 135#usize }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let i3 ← Slice.index_usize b 68#usize
      let i4 ← lift (UScalar.cast .Usize i3)
      let «class» ←
        Array.index_usize
          (Array.make 4#usize [
            firm.pads.Class.Bits, firm.pads.Class.Long, firm.pads.Class.Short,
            firm.pads.Class.Wide
            ]) i4
      let i5 ← firm.spot.number b 69#usize
      let round ← lift (i5 &&& 65535#usize)
      let first ← firm.spot.number b 135#usize
      let count ← firm.spot.number b 139#usize
      let step ← firm.spot.number b 143#usize
      let i6 ← core.num.U32.count_ones set
      let size ← lift (UScalar.cast .Usize i6)
      let a ← firm.spot.ENDS
      let class1 := read_discriminant «class»
      let i7 ← lift (IScalar.hcast .Usize class1)
      let «end» ← Array.index_usize a i7
      let wide ←
        firm.pads.Class.Insts.CoreCmpPartialEqClass.eq «class»
          firm.pads.Class.Wide
      let (rid1, view1, sizes) ←
        if 1#usize <= count
        then
          do
          let i8 ← lift (UScalar.cast_fromBool .Usize wide)
          let i9 ← firm.spot.MOST <<< i8
          if count <= i9
          then
            if step <= «end»
            then
              let i10 ← count - 1#usize
              let i11 ← i10 * step
              let i12 ← first + i11
              let view2 := to_slice_mut_back1 s5
              let rid2 := to_slice_mut_back s2
              ok (rid2, view2, decide (i12 < «end»))
            else
              let view2 := to_slice_mut_back1 s5
              let rid2 := to_slice_mut_back s2
              ok (rid2, view2, false)
          else
            let view2 := to_slice_mut_back1 s5
            let rid2 := to_slice_mut_back s2
            ok (rid2, view2, false)
        else
          let view2 := to_slice_mut_back1 s5
          let rid2 := to_slice_mut_back s2
          ok (rid2, view2, false)
      if sizes
      then
        if size < 2#usize
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i8 ← terms1.f + 2#usize
          if size > i8
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let i9 ← set >>> terms1.n
            if i9 != 0#u32
            then ok (core.result.Result.Err Abort.Malformed)
            else
              ok (core.result.Result.Ok
                {
                  rid := rid1,
                  set,
                  «class»,
                  round,
                  view := view1,
                  first,
                  count,
                  step
                })
      else ok (core.result.Result.Err Abort.Malformed)

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::list]: loop body 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.spot.Signed.list_loop.body
  (b : Slice Std.U8) (len : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec firm.spot.Signed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    firm.spot.Signed)) (alloc.vec.Vec firm.spot.Signed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← each * i
    let i2 ← i + 1#usize
    let i3 ← each * i2
    let x ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize x 0#usize
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← 1#usize + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) x { start := 1#usize, «end» := i6 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i7 ← 1#usize + len
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
        { start := i7 }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let out1 ←
      alloc.vec.Vec.push out ({ «by» := i5, values := v, signature := v1 } :
        firm.spot.Signed)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::list]: loop 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.spot.Signed.list_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (len : Std.Usize)
  (each : Std.Usize) (out : alloc.vec.Vec firm.spot.Signed) :
  Result (alloc.vec.Vec firm.spot.Signed)
  := do
  loop
    (fun (iter1, out1) => firm.spot.Signed.list_loop.body b len each iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::list]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Signed.list
  (b : Slice Std.U8) (len : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec firm.spot.Signed) Abort)
  := do
  let i ← 1#usize + len
  let each ← i + firm.claims.SIGNATURE_BYTES
  let i1 := Slice.len b
  let b1 ← core.num.Usize.is_multiple_of i1 each
  if b1
  then
    let i2 := Slice.len b
    let i3 ← i2 / each
    let out ←
      firm.spot.Signed.list_loop { start := 0#usize, «end» := i3 } b len each
        (alloc.vec.Vec.new firm.spot.Signed)
    ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [seed_engine::firm::spot::tested]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.tested
  (keys1 : keys.Keys) (roster : firm.claims.Roster) (request : Slice Std.U8)
  (without : Std.U64) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let i := Slice.len request
  if i < firm.spot.BYTES
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
        { «end» := firm.spot.BYTES }
    let r ← firm.spot.Spot.decode keys1.terms s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := firm.spot.BYTES }
      let i1 ← firm.spot.Spot.bytes val
      let r1 ← firm.spot.Signed.list s1 i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i2 := alloc.vec.Vec.len val1
        if i2 != 2#usize
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i3 ← firm.rule.TWO_SIGNATURES
          let b ← rule.off without i3
          let second : Bool ←
            if b
            then ok true
            else
              do
              let s2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  firm.spot.Signed) val1 1#usize
              firm.spot.Spot.holds val roster keys1.name s2
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              firm.spot.Signed) val1 0#usize
          let s3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              firm.spot.Signed) val1 1#usize
          let differ : Bool ←
            if s2.by != s3.by
            then
              do
              let s4 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  firm.spot.Signed) val1 0#usize
              let s5 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  firm.spot.Signed) val1 1#usize
              alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8
                s4.values s5.values
            else ok false
          if differ
          then
            let s4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                firm.spot.Signed) val1 0#usize
            let b1 ← firm.spot.Spot.holds val roster keys1.name s4
            if b1
            then
              if second
              then
                let out := alloc.vec.Vec.with_capacity Std.U8 32#usize
                let a ← firm.claims.Roster.impl.kid roster
                let k1 ← firm.crew.point keys1 a val.set
                let k2 ← ct.open k.K.Insts.CoreMarkerCopy k1
                let out1 ← k.K.encode k2 out
                let a1 ← firm.spot.Spot.digest val keys1.name
                ok (core.result.Result.Ok (a1, out1))
              else ok (core.result.Result.Err Abort.Test)
            else ok (core.result.Result.Err Abort.Test)
          else ok (core.result.Result.Err Abort.Test)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::spot::point]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.point
  (keys1 : keys.Keys) (roster : firm.claims.Roster) (request : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  firm.spot.tested keys1 roster request 0#u64

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::put]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Signed.put
  (self : firm.spot.Signed) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 self.by)
  let out1 ← alloc.vec.Vec.push out i
  let s := alloc.vec.Vec.deref self.values
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let s1 := alloc.vec.Vec.deref self.signature
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::put_all]: loop body 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.spot.Signed.put_all_loop.body
  (list : Slice firm.spot.Signed) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize list i
    let out1 ← firm.spot.Signed.put s out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::put_all]: loop 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.spot.Signed.put_all_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice firm.spot.Signed)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.spot.Signed.put_all_loop.body list iter1 out1)
    (iter, out)

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::put_all]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Signed.put_all
  (list : Slice firm.spot.Signed) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len list
  firm.spot.Signed.put_all_loop { start := 0#usize, «end» := i } list out

/-- [seed_engine::firm::spot::refuted]: loop body 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.spot.refuted_loop.body
  (claims : Slice firm.spot.Signed) (value : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize claims i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        s.values ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 value
    if b
    then
      let s2 ← Slice.index_usize claims i
      let i1 ← 1#u32 <<< s2.by
      let out1 ← lift (out ||| i1)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::spot::refuted]: loop 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.spot.refuted_loop
  (iter : core.ops.range.Range Std.Usize) (claims : Slice firm.spot.Signed)
  (value : Slice Std.U8) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => firm.spot.refuted_loop.body claims value iter1 out1)
    (iter, out)

/-- [seed_engine::firm::spot::refuted]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.refuted
  (claims : Slice firm.spot.Signed) (value : Slice Std.U8) (out : Std.U32) :
  Result Std.U32
  := do
  let i := Slice.len claims
  firm.spot.refuted_loop { start := 0#usize, «end» := i } claims value out

/-- [seed_engine::firm::spot::decoded]: loop body 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.spot.decoded_loop.body
  (points : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (Option (alloc.vec.Vec store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some all))
  | some i =>
    let v ← Slice.index_usize points i
    let i1 := alloc.vec.Vec.len v
    if i1 != 32#usize
    then ok (done none)
    else
      let v1 ← Slice.index_usize points i
      let s := alloc.vec.Vec.deref v1
      let k1 ← k.K.decode s
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let all1 ← alloc.vec.Vec.push all (store.Data.K ret)
      ok (cont (iter1, all1))

/-- [seed_engine::firm::spot::decoded]: loop 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.spot.decoded_loop
  (iter : core.ops.range.Range Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec store.Data) :
  Result (Option (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, all1) => firm.spot.decoded_loop.body points iter1 all1)
    (iter, all)

/-- [seed_engine::firm::spot::decoded]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.decoded
  (points : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec store.Data))
  := do
  let i := Slice.len points
  let all := alloc.vec.Vec.with_capacity store.Data i
  let i1 := Slice.len points
  firm.spot.decoded_loop { start := 0#usize, «end» := i1 } points all

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::key]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.key
  (terms1 : keys.Terms) (holders : Std.U32)
  (points : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (Std.U32 × (Array Std.U8 32#usize)))
  := do
  let o ← firm.spot.decoded points
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let o1 ← firm.fit.agree terms1 program.Ring.K 1#usize holders s
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 := alloc.vec.Vec.deref val
      let kept ← firm.fit.kept holders val1 s1
      let s2 := alloc.vec.Vec.deref kept
      let d ←
        firm.fit.read terms1 program.Ring.K 1#usize val1 s2 (firm.fit.At.Slot
          0#usize)
      let s3 ← store.Data.k d
      let k1 ← Slice.index_usize s3 0#usize
      let a ← firm.crew.key k1
      ok (some (val1, a))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.U32 × (Array Std.U8 32#usize)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.U32 × (Array Std.U8 32#usize)) residual

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::residues]: loop body 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.spot.Spot.residues_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (all : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let i3 ← i2 * i1
    let i4 ← i + i3
    let i5 ← Slice.index_usize all i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::residues]: loop 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.spot.Spot.residues_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (all : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.spot.Spot.residues_loop.body i i1 all iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::residues]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.residues
  (self : firm.spot.Spot) (all : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 self.count
  firm.spot.Spot.residues_loop { start := 0#usize, «end» := self.count }
    self.first self.step all out

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::bits]: loop body 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.spot.Spot.bits_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (all : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let i3 ← i2 * i1
    let «at» ← i + i3
    let i4 ← «at» / 8#usize
    let i5 ← Slice.index_usize all i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← «at» % 8#usize
    let i8 ← i6 >>> i7
    let i9 ← lift (i8 &&& 1#u32)
    let out1 ← alloc.vec.Vec.push out i9
    ok (cont (iter1, out1))

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::bits]: loop 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.spot.Spot.bits_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (all : Slice Std.U8) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.spot.Spot.bits_loop.body i i1 all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::bits]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.bits
  (self : firm.spot.Spot) (all : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 self.count
  firm.spot.Spot.bits_loop { start := 0#usize, «end» := self.count } 
    self.first self.step all out

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::value]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.value
  (self : firm.spot.Spot) (setup1 : Array Std.U8 64#usize)
  (key : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← self.count - 1#usize
  let i1 ← i * self.step
  let i2 ← self.first + i1
  let «end» ← i2 + 1#usize
  let bits ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class
      firm.pads.Class.Bits
  let s ← lift (Array.to_slice (Array.make 1#usize [ key ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ self.set ]))
  let end1 ← if bits
             then core.num.Usize.div_ceil «end» 8#usize
             else ok «end»
  let all ←
    firm.pads.streams
      {
        setup := setup1,
        round := self.round,
        view := self.view,
        «class» := self.class
      } s s1 end1
  let (v, v1, values) ←
    if bits
    then
      do
      let (v2, v3) := all
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v2 0#usize
      let s2 := alloc.vec.Vec.deref v4
      let values1 ← firm.spot.Spot.bits self s2
      ok (v2, v3, values1)
    else
      do
      let (v2, v3) := all
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v3 0#usize
      let s2 := alloc.vec.Vec.deref v4
      let values1 ← firm.spot.Spot.residues self s2
      ok (v2, v3, values1)
  let i3 ← firm.spot.Spot.bytes self
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let s2 := alloc.vec.Vec.deref values
  let i4 := read_discriminant self.class
  let i5 ← lift (IScalar.hcast .Usize i4)
  let i6 ←
    Array.index_usize
      (Array.make 4#usize [ 1#usize, 23#usize, 10#usize, 16#usize ]) i5
  let out1 ← wire.put_values out s2 i6
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) values
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) v1
  ok out1

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::named]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.named
  (self : firm.spot.Spot) (p : (keys.Terms × (Array Std.U8 64#usize)))
  (claims : Slice firm.spot.Signed) (holders : Std.U32)
  (points : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option Std.U32)
  := do
  let (terms1, setup1) := p
  let o ← firm.spot.Spot.key terms1 holders points
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (good, key) := val
    let v ← firm.spot.Spot.value self setup1 key
    let s := alloc.vec.Vec.deref v
    let i ← lift (~~~ good)
    let i1 ← lift (holders &&& i)
    let i2 ← firm.spot.refuted claims s i1
    ok (some i2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.U32 residual

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::values]: loop body 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.spot.Signed.impl.values_loop.body
  (list : Slice firm.spot.Signed) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize list i
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 s.values
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::values]: loop 0:
    Source: 'seed-engine/src/firm/spot.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.spot.Signed.impl.values_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice firm.spot.Signed)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => firm.spot.Signed.impl.values_loop.body list iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Signed}::values]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Signed.impl.values
  (list : Slice firm.spot.Signed) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len list
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len list
  firm.spot.Signed.impl.values_loop { start := 0#usize, «end» := i1 } list out

/-- [seed_engine::firm::spot::{impl core::clone::Clone for seed_engine::firm::spot::Spot}::clone]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.Insts.CoreCloneClone.clone
  (self : firm.spot.Spot) : Result firm.spot.Spot := do
  ok self

/-- Trait implementation: [seed_engine::firm::spot::{impl core::clone::Clone for seed_engine::firm::spot::Spot}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
def _root_.seed_engine.firm.spot.Spot.Insts.CoreCloneClone : core.clone.Clone firm.spot.Spot := {
  clone := firm.spot.Spot.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::spot::{impl core::marker::Copy for seed_engine::firm::spot::Spot}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
def _root_.seed_engine.firm.spot.Spot.Insts.CoreMarkerCopy : core.marker.Copy firm.spot.Spot := {
  cloneInst := firm.spot.Spot.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::spot::{impl core::marker::StructuralPartialEq for seed_engine::firm::spot::Spot}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
def _root_.seed_engine.firm.spot.Spot.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.spot.Spot := {
}

/-- [seed_engine::firm::spot::{impl core::cmp::PartialEq<seed_engine::firm::spot::Spot> for seed_engine::firm::spot::Spot}::eq]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.Insts.CoreCmpPartialEqSpot.eq
  (self : firm.spot.Spot) (other : firm.spot.Spot) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rid
      other.rid
  if b
  then
    if self.set = other.set
    then
      let b1 ←
        firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class other.class
      if b1
      then
        if self.round = other.round
        then
          let b2 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              self.view other.view
          if b2
          then
            if self.first = other.first
            then
              if self.count = other.count
              then ok (self.step = other.step)
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::firm::spot::{impl core::cmp::PartialEq<seed_engine::firm::spot::Spot> for seed_engine::firm::spot::Spot}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
impl_def firm.spot.Spot.Insts.CoreCmpPartialEqSpot : core.cmp.PartialEq
  firm.spot.Spot firm.spot.Spot := {
  eq := firm.spot.Spot.Insts.CoreCmpPartialEqSpot.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.spot.Spot.Insts.CoreCmpPartialEqSpot
}

/-- [seed_engine::firm::spot::{impl core::cmp::Eq for seed_engine::firm::spot::Spot}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.spot.Spot) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::spot::{impl core::cmp::Eq for seed_engine::firm::spot::Spot}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
def _root_.seed_engine.firm.spot.Spot.Insts.CoreCmpEq : core.cmp.Eq firm.spot.Spot := {
  partialEqInst := firm.spot.Spot.Insts.CoreCmpPartialEqSpot
  assert_fields_are_eq := firm.spot.Spot.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::spot::{impl core::clone::Clone for seed_engine::firm::spot::Signed}::clone]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Signed.Insts.CoreCloneClone.clone
  (self : firm.spot.Signed) : Result firm.spot.Signed := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.by)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.values
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.signature
  ok { «by» := i, values := v, signature := v1 }

/-- Trait implementation: [seed_engine::firm::spot::{impl core::clone::Clone for seed_engine::firm::spot::Signed}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
def _root_.seed_engine.firm.spot.Signed.Insts.CoreCloneClone : core.clone.Clone firm.spot.Signed
  := {
  clone := firm.spot.Signed.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::spot::{impl core::marker::StructuralPartialEq for seed_engine::firm::spot::Signed}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
def _root_.seed_engine.firm.spot.Signed.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.spot.Signed := {
}

/-- [seed_engine::firm::spot::{impl core::cmp::PartialEq<seed_engine::firm::spot::Signed> for seed_engine::firm::spot::Signed}::eq]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Signed.Insts.CoreCmpPartialEqSigned.eq
  (self : firm.spot.Signed) (other : firm.spot.Signed) : Result Bool := do
  if self.by = other.by
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.values
        other.values
    if b
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.signature
        other.signature
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::firm::spot::{impl core::cmp::PartialEq<seed_engine::firm::spot::Signed> for seed_engine::firm::spot::Signed}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
impl_def firm.spot.Signed.Insts.CoreCmpPartialEqSigned : core.cmp.PartialEq
  firm.spot.Signed firm.spot.Signed := {
  eq := firm.spot.Signed.Insts.CoreCmpPartialEqSigned.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.spot.Signed.Insts.CoreCmpPartialEqSigned
}

/-- [seed_engine::firm::spot::{impl core::cmp::Eq for seed_engine::firm::spot::Signed}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Signed.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.spot.Signed) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::spot::{impl core::cmp::Eq for seed_engine::firm::spot::Signed}]
    Source: 'seed-engine/src/firm/spot.rs' -/
@[reducible]
def _root_.seed_engine.firm.spot.Signed.Insts.CoreCmpEq : core.cmp.Eq firm.spot.Signed := {
  partialEqInst := firm.spot.Signed.Insts.CoreCmpPartialEqSigned
  assert_fields_are_eq := firm.spot.Signed.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::spot::{seed_engine::firm::spot::Spot}::request]:
    Source: 'seed-engine/src/firm/spot.rs' -/
def _root_.seed_engine.firm.spot.Spot.request
  (self : firm.spot.Spot) (claims : Array firm.spot.Signed 2#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← firm.spot.Spot.encode self
  let s ← Array.index_usize claims 0#usize
  let out1 ← firm.spot.Signed.put s out
  let s1 ← Array.index_usize claims 1#usize
  firm.spot.Signed.put s1 out1

end seed_engine
