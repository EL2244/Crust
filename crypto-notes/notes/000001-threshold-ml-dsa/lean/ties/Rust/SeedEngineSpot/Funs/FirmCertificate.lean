-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSpot.Types
import Rust.SeedEngineSpot.Funs.CheckProve
import Rust.SeedEngineSpot.Funs.FirmClaims
import Rust.SeedEngineSpot.Funs.FirmFit
import Rust.SeedEngineSpot.Funs.FirmSpot
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::certificate::mark]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.mark_loop.body
  (rings : Slice program.Ring) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ← Array.index_usize check.prove.RINGS i
    let b ←
      core.slice.Slice.contains program.Ring.Insts.CoreCmpPartialEqRing rings r
    let i1 ← lift (UScalar.cast_fromBool .U8 b)
    let i2 ← i1 <<< i
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::certificate::mark]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.mark_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => firm.certificate.mark_loop.body rings iter1 out1)
    (iter, out)

/-- [seed_engine::firm::certificate::mark]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[reducible]
def _root_.seed_engine.firm.certificate.mark (rings : Slice program.Ring) : Result Std.U8 := do
  firm.certificate.mark_loop { start := 0#usize, «end» := check.prove.COUNT }
    rings 0#u8

/-- [seed_engine::firm::certificate::sign_value]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.sign_value
  (signer : firm.claims.Signer) (kid : Array Std.U8 64#usize)
  (summary : Array Std.U8 64#usize) (rings : Slice program.Ring)
  (values : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × firm.claims.Signer)
  := do
  let i ← firm.certificate.mark rings
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret values
  let s := alloc.vec.Vec.deref ret1
  firm.claims.Signer.sign signer kid firm.claims.Tag.Value summary s

/-- [seed_engine::firm::certificate::sign_point]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.sign_point
  (signer : firm.claims.Signer) (keys1 : keys.Keys)
  (roster : firm.claims.Roster) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    firm.claims.Signer)
  := do
  let r ← firm.spot.point keys1 roster request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (on, out) := val
    let a ← firm.claims.Roster.impl.kid roster
    let s := alloc.vec.Vec.deref out
    let (signature, signer1) ←
      firm.claims.Signer.sign signer a firm.claims.Tag.Point on s
    let s1 := alloc.vec.Vec.deref signature
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (core.result.Result.Ok out1, signer1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, signer)

/-- [seed_engine::firm::certificate::of_account]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.of_account
  (j : Std.Usize) (summary : Array Std.U8 64#usize) (signature : Slice Std.U8)
  (rings : Slice program.Ring) (values : Slice firm.spot.Signed) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 j)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ 0#u8, i ] : Array Std.U8
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ← lift (Array.to_slice summary)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 signature
  let i1 ← firm.certificate.mark rings
  let ret3 ← alloc.vec.Vec.push ret2 i1
  firm.spot.Signed.put_all values ret3

/-- [seed_engine::firm::certificate::of_key]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.of_key
  (spot : firm.spot.Spot) (claim : firm.spot.Signed)
  (points : Slice firm.spot.Signed) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 1#u8 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v ← firm.spot.Spot.encode spot
  let s := alloc.vec.Vec.deref v
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let ret2 ← firm.spot.Signed.put claim ret1
  firm.spot.Signed.put_all points ret2

/-- [seed_engine::firm::certificate::signers]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.signers_loop.body
  (terms1 : keys.Terms) (list : Slice firm.spot.Signed)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32)
    (core.result.Result Std.U32 Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let s ← Slice.index_usize list i
    if s.by >= terms1.n
    then ok (done (core.result.Result.Err Abort.Malformed))
    else
      let s1 ← Slice.index_usize list i
      let i1 ← out >>> s1.by
      if i1 != 0#u32
      then ok (done (core.result.Result.Err Abort.Malformed))
      else
        let s2 ← Slice.index_usize list i
        let i2 ← 1#u32 <<< s2.by
        let out1 ← lift (out ||| i2)
        ok (cont (iter1, out1))

/-- [seed_engine::firm::certificate::signers]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.signers_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (list : Slice firm.spot.Signed) (out : Std.U32) :
  Result (core.result.Result Std.U32 Abort)
  := do
  loop
    (fun (iter1, out1) => firm.certificate.signers_loop.body terms1 list iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::certificate::signers]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.signers
  (terms1 : keys.Terms) (list : Slice firm.spot.Signed) :
  Result (core.result.Result Std.U32 Abort)
  := do
  let i := Slice.len list
  firm.certificate.signers_loop { start := 0#usize, «end» := i } terms1 list
    0#u32

/-- [seed_engine::firm::certificate::marked]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.marked_loop.body
  (mark : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec program.Ring) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Ring)) (alloc.vec.Vec program.Ring))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← mark >>> i
    let i2 ← lift (i1 &&& 1#u8)
    if i2 = 1#u8
    then
      let r ← Array.index_usize check.prove.RINGS i
      let out1 ← alloc.vec.Vec.push out r
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::certificate::marked]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.marked_loop
  (iter : core.ops.range.Range Std.Usize) (mark : Std.U8)
  (out : alloc.vec.Vec program.Ring) :
  Result (alloc.vec.Vec program.Ring)
  := do
  loop
    (fun (iter1, out1) => firm.certificate.marked_loop.body mark iter1 out1)
    (iter, out)

/-- [seed_engine::firm::certificate::marked]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[reducible]
def _root_.seed_engine.firm.certificate.marked
  (mark : Std.U8) : Result (alloc.vec.Vec program.Ring) := do
  firm.certificate.marked_loop { start := 0#usize, «end» := check.prove.COUNT }
    mark (alloc.vec.Vec.new program.Ring)

/-- [seed_engine::firm::certificate::values_hold]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.values_hold_loop.body
  (roster : firm.claims.Roster) (summary : Array Std.U8 64#usize)
  (mark : Std.U8) (list : Slice firm.spot.Signed)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ mark ] : Array Std.U8
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s ← Slice.index_usize list i
    let s1 := alloc.vec.Vec.deref s.values
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s1
    let s2 ← Slice.index_usize list i
    let s3 := alloc.vec.Vec.deref ret1
    let s4 ← Slice.index_usize list i
    let s5 := alloc.vec.Vec.deref s4.signature
    let b ←
      firm.claims.Roster.holds roster firm.claims.Tag.Value s2.by summary s3 s5
    ok (cont (iter1, good && b))

/-- [seed_engine::firm::certificate::values_hold]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.values_hold_loop
  (iter : core.ops.range.Range Std.Usize) (roster : firm.claims.Roster)
  (summary : Array Std.U8 64#usize) (mark : Std.U8)
  (list : Slice firm.spot.Signed) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.certificate.values_hold_loop.body roster
      summary mark list iter1 good1)
    (iter, good)

/-- [seed_engine::firm::certificate::values_hold]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.values_hold
  (roster : firm.claims.Roster) (summary : Array Std.U8 64#usize)
  (mark : Std.U8) (list : Slice firm.spot.Signed) (good : Bool) :
  Result Bool
  := do
  let i := Slice.len list
  firm.certificate.values_hold_loop { start := 0#usize, «end» := i } roster
    summary mark list good

/-- [seed_engine::firm::certificate::points]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.points_loop.body
  (ring : program.Ring) (list : Slice firm.spot.Signed) («at» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (core.result.Result (alloc.vec.Vec store.Data) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let s ← Slice.index_usize list i
    let i1 ← «at» + len
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        s.values { start := «at», «end» := i1 }
    let r ← store.Data.decode ring 1#usize s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec store.Data) (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [seed_engine::firm::certificate::points]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.points_loop
  (iter : core.ops.range.Range Std.Usize) (ring : program.Ring)
  (list : Slice firm.spot.Signed) («at» : Std.Usize)
  (out : alloc.vec.Vec store.Data) (len : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  loop
    (fun (iter1, out1) => firm.certificate.points_loop.body ring list «at» len
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::certificate::points]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.points
  (ring : program.Ring) (list : Slice firm.spot.Signed) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  let len ← program.Ring.bytes ring 1#usize
  let i := Slice.len list
  firm.certificate.points_loop { start := 0#usize, «end» := i } ring list «at»
    (alloc.vec.Vec.new store.Data) len

/-- [seed_engine::firm::certificate::lower]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.lower_loop.body
  (last : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (points : Slice store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data))
    (Slice store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k1 =>
    let i ← last - k1
    let i1 ← i - 1#usize
    let i2 ← last - k1
    let points1 ← core.slice.Slice.swap points i1 i2
    ok (cont (iter1, points1))

/-- [seed_engine::firm::certificate::lower]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.lower_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice store.Data)
  (last : Std.Usize) :
  Result (Slice store.Data)
  := do
  loop
    (fun (iter1, points1) => firm.certificate.lower_loop.body last iter1
      points1)
    (iter, points)

/-- [seed_engine::firm::certificate::lower]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.lower
  (points : Slice store.Data) (rank : Std.Usize) :
  Result (Slice store.Data)
  := do
  let i := Slice.len points
  let last ← i - 1#usize
  let i1 ← last - rank
  firm.certificate.lower_loop { start := 0#usize, «end» := i1 } points last

/-- [seed_engine::firm::certificate::off]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.off
  (terms1 : keys.Terms) (ring : program.Ring) (list : Slice firm.spot.Signed)
  («at» : Std.Usize) (holders : Std.U32) (j : Std.Usize) :
  Result (core.result.Result Std.U32 Abort)
  := do
  let r ← firm.certificate.points ring list «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← program.Ring.bytes ring 1#usize
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let s := alloc.vec.Vec.deref v
    let r1 ← store.Data.decode ring 1#usize s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let val2 ← alloc.vec.Vec.push val val1
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val2)
      let i1 ← 1#u32 <<< j
      let i2 ← i1 - 1#u32
      let i3 ← lift (holders &&& i2)
      let i4 ← core.num.U32.count_ones i3
      let i5 ← lift (UScalar.cast .Usize i4)
      let s2 ← firm.certificate.lower s1 i5
      let i6 ← 1#u32 <<< j
      let i7 ← lift (holders ||| i6)
      let val3 := deref_mut_back s2
      let s3 := alloc.vec.Vec.deref val3
      let o ← firm.fit.agree terms1 ring 1#usize i7 s3
      match o with
      | none => ok (core.result.Result.Err Abort.Test)
      | some fits =>
        let i8 ← 1#u32 <<< j
        let i9 ← lift (holders ||| i8)
        let i10 ← lift (~~~ fits)
        let i11 ← lift (i9 &&& i10)
        ok (core.result.Result.Ok i11)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U32 (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::certificate::all_off]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.all_off_loop.body
  (terms1 : keys.Terms) (rings : Slice program.Ring)
  (list : Slice firm.spot.Signed) (holders : Std.U32) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U32)
    (core.result.Result Std.U32 Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some r =>
    let r1 ← Slice.index_usize rings r
    let r2 ← firm.certificate.off terms1 r1 list «at» holders j
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← lift (out ||| val)
      let r3 ← Slice.index_usize rings r
      let i ← program.Ring.bytes r3 1#usize
      let at1 ← «at» + i
      ok (cont (iter1, at1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U32 (core.convert.FromSame Abort) residual
      ok (done r3)

/-- [seed_engine::firm::certificate::all_off]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.all_off_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (rings : Slice program.Ring) (list : Slice firm.spot.Signed)
  (holders : Std.U32) (j : Std.Usize) («at» : Std.Usize) (out : Std.U32) :
  Result (core.result.Result Std.U32 Abort)
  := do
  loop
    (fun (iter1, at1, out1) => firm.certificate.all_off_loop.body terms1 rings
      list holders j iter1 at1 out1)
    (iter, «at», out)

/-- [seed_engine::firm::certificate::all_off]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.all_off
  (terms1 : keys.Terms) (rings : Slice program.Ring)
  (list : Slice firm.spot.Signed) (holders : Std.U32) (j : Std.Usize) :
  Result (core.result.Result Std.U32 Abort)
  := do
  let i := Slice.len rings
  firm.certificate.all_off_loop { start := 0#usize, «end» := i } terms1 rings
    list holders j 0#usize 0#u32

/-- [seed_engine::firm::certificate::account]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.account
  (terms1 : keys.Terms) (roster : firm.claims.Roster) (b : Slice Std.U8) :
  Result (core.result.Result Std.U32 Abort)
  := do
  let head ← 66#usize + firm.claims.SIGNATURE_BYTES
  let i := Slice.len b
  if i < head
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← head - 1#usize
    let i2 ← Slice.index_usize b i1
    if i2 = 0#u8
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i3 ← head - 1#usize
      let i4 ← Slice.index_usize b i3
      let i5 ← i4 >>> check.prove.COUNT
      if i5 != 0#u8
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i6 ← Slice.index_usize b 0#usize
        let j ← lift (UScalar.cast .Usize i6)
        let summary := Array.repeat 64#usize 0#u8
        let i7 ← head - 1#usize
        let i8 ← Slice.index_usize b i7
        let rings ← firm.certificate.marked i8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut summary)
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 1#usize, «end» := 65#usize }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := head }
        let s4 := alloc.vec.Vec.deref rings
        let i9 ← program.Ring.elements s4
        let r ← firm.spot.Signed.list s3 i9
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s5 := alloc.vec.Vec.deref val
          let r1 ← firm.certificate.signers terms1 s5
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let summary1 := to_slice_mut_back s2
            let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let i10 ← head - 1#usize
            let s7 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := 65#usize, «end» := i10 }
            let good ←
              firm.claims.Roster.holds roster firm.claims.Tag.Summary j
                summary1 s6 s7
            let i11 ← head - 1#usize
            let i12 ← Slice.index_usize b i11
            let s8 := alloc.vec.Vec.deref val
            let b1 ← firm.certificate.values_hold roster summary1 i12 s8 good
            if b1
            then
              let i13 ← val1 >>> j
              let i14 ← lift (i13 &&& 1#u32)
              if i14 = 1#u32
              then ok (core.result.Result.Err Abort.Test)
              else
                let s9 := alloc.vec.Vec.deref rings
                let s10 := alloc.vec.Vec.deref val
                firm.certificate.all_off terms1 s9 s10 val1 j
            else ok (core.result.Result.Err Abort.Test)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Std.U32 (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.U32 (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::certificate::points_hold]: loop body 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.certificate.points_hold_loop.body
  (roster : firm.claims.Roster) (on : Array Std.U8 64#usize)
  (list : Slice firm.spot.Signed) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s ← Slice.index_usize list i
    let s1 ← Slice.index_usize list i
    let s2 := alloc.vec.Vec.deref s1.values
    let s3 ← Slice.index_usize list i
    let s4 := alloc.vec.Vec.deref s3.signature
    let b ← firm.claims.Roster.holds roster firm.claims.Tag.Point s.by on s2 s4
    ok (cont (iter1, good && b))

/-- [seed_engine::firm::certificate::points_hold]: loop 0:
    Source: 'seed-engine/src/firm/certificate.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.certificate.points_hold_loop
  (iter : core.ops.range.Range Std.Usize) (roster : firm.claims.Roster)
  (on : Array Std.U8 64#usize) (list : Slice firm.spot.Signed) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.certificate.points_hold_loop.body roster on
      list iter1 good1)
    (iter, good)

/-- [seed_engine::firm::certificate::points_hold]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.points_hold
  (roster : firm.claims.Roster) (on : Array Std.U8 64#usize)
  (list : Slice firm.spot.Signed) (good : Bool) :
  Result Bool
  := do
  let i := Slice.len list
  firm.certificate.points_hold_loop { start := 0#usize, «end» := i } roster on
    list good

/-- [seed_engine::firm::certificate::key]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.key
  (terms1 : keys.Terms) (setup1 : Array Std.U8 64#usize)
  (roster : firm.claims.Roster) (b : Slice Std.U8) :
  Result (core.result.Result Std.U32 Abort)
  := do
  let i := Slice.len b
  if i < firm.spot.BYTES
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := firm.spot.BYTES }
    let r ← firm.spot.Spot.decode terms1 s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← firm.spot.BYTES + 1#usize
      let i2 ← firm.spot.Spot.bytes val
      let i3 ← i1 + i2
      let «end» ← i3 + firm.claims.SIGNATURE_BYTES
      let i4 := Slice.len b
      if i4 < «end»
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := firm.spot.BYTES, «end» }
        let i5 ← firm.spot.Spot.bytes val
        let r1 ← firm.spot.Signed.list s1 i5
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := «end» }
          let r2 ← firm.spot.Signed.list s2 32#usize
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s3 := alloc.vec.Vec.deref val2
            let r3 ← firm.certificate.signers terms1 s3
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let on ← firm.spot.Spot.digest val setup1
              let s4 := alloc.vec.Vec.deref val2
              let s5 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  firm.spot.Signed) val1 0#usize
              let b1 ← firm.spot.Spot.holds val roster setup1 s5
              let b2 ← firm.certificate.points_hold roster on s4 b1
              if b2
              then
                let s6 := alloc.vec.Vec.deref val1
                let s7 := alloc.vec.Vec.deref val2
                let v ← firm.spot.Signed.impl.values s7
                let s8 := alloc.vec.Vec.deref v
                let o ← firm.spot.Spot.named val (terms1, setup1) s6 val3 s8
                core.option.Option.ok_or o Abort.Test
              else ok (core.result.Result.Err Abort.Test)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Std.U32 (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Std.U32 (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.U32 (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::certificate::judge]:
    Source: 'seed-engine/src/firm/certificate.rs' -/
def _root_.seed_engine.firm.certificate.judge
  (terms1 : keys.Terms) (setup1 : Array Std.U8 64#usize)
  (roster : firm.claims.Roster) (certificate : Slice Std.U8) :
  Result (core.result.Result Std.U32 Abort)
  := do
  let o ← core.slice.Slice.first certificate
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some i =>
    match i with
    | 0#uscalar =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) certificate
          { start := 1#usize }
      let r ← firm.certificate.account terms1 roster s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if val = 0#u32
        then ok (core.result.Result.Err Abort.Test)
        else ok (core.result.Result.Ok val)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U32 (core.convert.FromSame Abort) residual
    | 1#uscalar =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) certificate
          { start := 1#usize }
      let r ← firm.certificate.key terms1 setup1 roster s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if val = 0#u32
        then ok (core.result.Result.Err Abort.Test)
        else ok (core.result.Result.Ok val)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U32 (core.convert.FromSame Abort) residual
    | _ => ok (core.result.Result.Err Abort.Malformed)

end seed_engine
