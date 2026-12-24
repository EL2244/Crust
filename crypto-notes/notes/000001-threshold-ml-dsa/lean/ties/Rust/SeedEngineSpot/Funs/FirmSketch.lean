-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSpot.Types
import Rust.SeedEngineSpot.Funs.FirmClaims
import Rust.SeedEngineSpot.Funs.FirmFit
import Rust.SeedEngineSpot.Funs.FirmSpot
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::sketch::differ]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.differ
  (pair : Std.U32) (claims : Slice firm.spot.Signed) : Result Bool := do
  let i ← core.num.U32.count_ones pair
  let good : Bool ←
    if i = 2#u32
    then let i1 := Slice.len claims
         ok (i1 = 2#usize)
    else ok false
  if good
  then
    let v ← program.members pair
    let s ← Slice.index_usize claims 0#usize
    let s1 ← Slice.index_usize claims 1#usize
    let b ←
      alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq Global
        core.cmp.PartialEqUsize v (Array.make 2#usize [ s.by, s1.by ])
    if b
    then
      let s2 ← Slice.index_usize claims 0#usize
      let s3 ← Slice.index_usize claims 1#usize
      alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 s2.values
        s3.values
    else ok false
  else ok false

/-- [seed_engine::firm::sketch::all_hold]: loop body 0:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sketch.all_hold_loop.body
  (roster : firm.claims.Roster) (tag : firm.claims.Tag)
  (on : Array Std.U8 64#usize) (list : Slice firm.spot.Signed)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    if good
    then
      let s ← Slice.index_usize list i
      let s1 ← Slice.index_usize list i
      let s2 := alloc.vec.Vec.deref s1.values
      let s3 ← Slice.index_usize list i
      let s4 := alloc.vec.Vec.deref s3.signature
      let good1 ← firm.claims.Roster.holds roster tag s.by on s2 s4
      ok (cont (iter1, good1))
    else ok (cont (iter1, false))

/-- [seed_engine::firm::sketch::all_hold]: loop 0:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sketch.all_hold_loop
  (iter : core.ops.range.Range Std.Usize) (roster : firm.claims.Roster)
  (tag : firm.claims.Tag) (on : Array Std.U8 64#usize)
  (list : Slice firm.spot.Signed) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.sketch.all_hold_loop.body roster tag on list
      iter1 good1)
    (iter, good)

/-- [seed_engine::firm::sketch::all_hold]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[reducible]
def _root_.seed_engine.firm.sketch.all_hold
  (roster : firm.claims.Roster) (tag : firm.claims.Tag)
  (on : Array Std.U8 64#usize) (list : Slice firm.spot.Signed)
  (count : Std.Usize) (good : Bool) :
  Result Bool
  := do
  firm.sketch.all_hold_loop { start := 0#usize, «end» := count } roster tag on
    list good

/-- [seed_engine::firm::sketch::tested]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.tested
  (roster : firm.claims.Roster) (pair : Std.U32) (on : Array Std.U8 64#usize)
  (claims : Slice firm.spot.Signed) (without : Std.U64) :
  Result Bool
  := do
  let i ← firm.rule.TWO_SIGNATURES
  let b ← rule.off without i
  let count ← if b
              then ok 1#usize
              else ok 2#usize
  let b1 ← firm.sketch.differ pair claims
  firm.sketch.all_hold roster firm.claims.Tag.Sketch on claims count b1

/-- [seed_engine::firm::sketch::disputed]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.disputed
  (roster : firm.claims.Roster) (pair : Std.U32) (on : Array Std.U8 64#usize)
  (claims : Slice firm.spot.Signed) :
  Result Bool
  := do
  firm.sketch.tested roster pair on claims 0#u64

/-- [seed_engine::firm::sketch::shown]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.shown
  (keys1 : keys.Keys) (roster : firm.claims.Roster)
  (p : (Std.U32 × (Array Std.U8 64#usize))) (claims : Slice firm.spot.Signed)
  (without : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let (pair, on) := p
  let i ← pair >>> keys1.terms.n
  if i != 0#u32
  then ok (core.result.Result.Err Abort.Test)
  else
    let b ← firm.sketch.tested roster pair on claims without
    if b
    then
      let out := alloc.vec.Vec.with_capacity Std.U8 32#usize
      let a ← firm.claims.Roster.impl.kid roster
      let k1 ← firm.crew.point keys1 a pair
      let k2 ← ct.open k.K.Insts.CoreMarkerCopy k1
      let out1 ← k.K.encode k2 out
      ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Test)

/-- [seed_engine::firm::sketch::point]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.point
  (keys1 : keys.Keys) (roster : firm.claims.Roster) (pair : Std.U32)
  (on : Array Std.U8 64#usize) (claims : Slice firm.spot.Signed) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  firm.sketch.shown keys1 roster (pair, on) claims 0#u64

/-- [seed_engine::firm::sketch::mask_in]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.mask_in
  (ring : program.Ring) (answer : Slice Std.U8) :
  Result (core.result.Result store.Data Abort)
  := do
  let i := Slice.len answer
  if i < 32#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) answer
        { start := 32#usize }
    store.Data.decode ring 1#usize s

/-- [seed_engine::firm::sketch::formed]: loop body 0:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sketch.formed_loop.body
  (ring : program.Ring) (all : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (good : Std.U32)
  (keys1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (masks : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec store.Data))
    (Std.U32 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, keys1, masks))
  | some i =>
    let v ← Slice.index_usize answers i
    let s := alloc.vec.Vec.deref v
    let r ← firm.sketch.mask_in ring s
    match r with
    | core.result.Result.Ok x =>
      let i1 ← Slice.index_usize all i
      let i2 ← 1#u32 <<< i1
      let good1 ← lift (good ||| i2)
      let v1 ← Slice.index_usize answers i
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v1 { «end» := 32#usize }
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let keys2 ← alloc.vec.Vec.push keys1 v2
      let masks1 ← alloc.vec.Vec.push masks x
      ok (cont (iter1, good1, keys2, masks1))
    | core.result.Result.Err _ => ok (cont (iter1, good, keys1, masks))

/-- [seed_engine::firm::sketch::formed]: loop 0:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sketch.formed_loop
  (iter : core.ops.range.Range Std.Usize) (ring : program.Ring)
  (all : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8))
  (good : Std.U32) (keys1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (masks : alloc.vec.Vec store.Data) :
  Result (Std.U32 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    store.Data))
  := do
  loop
    (fun (iter1, good1, keys2, masks1) => firm.sketch.formed_loop.body ring all
      answers iter1 good1 keys2 masks1)
    (iter, good, keys1, masks)

/-- [seed_engine::firm::sketch::formed]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[reducible]
def _root_.seed_engine.firm.sketch.formed
  (ring : program.Ring) (all : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) :
  Result (Std.U32 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    store.Data))
  := do
  firm.sketch.formed_loop { start := 0#usize, «end» := count } ring all answers
    0#u32 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) (alloc.vec.Vec.new
    store.Data)

/-- [seed_engine::firm::sketch::open]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.open
  (terms1 : keys.Terms) (ring : program.Ring) (holders : Std.U32)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option firm.sketch.Opened)
  := do
  let all ← program.members holders
  let i := alloc.vec.Vec.len all
  let i1 := Slice.len answers
  let count ←
    if i = i1
    then
      do
      let b ← program.Ring.whole ring
      if b
      then ok (alloc.vec.Vec.len all)
      else ok 0#usize
    else ok 0#usize
  let s := alloc.vec.Vec.deref all
  let (good, keys1, masks) ← firm.sketch.formed ring s answers count
  let s1 := alloc.vec.Vec.deref keys1
  let o ← firm.spot.Spot.key terms1 good s1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (first, key) := val
    let s2 := alloc.vec.Vec.deref masks
    let o1 ← firm.fit.agree terms1 ring 1#usize good s2
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 := alloc.vec.Vec.deref masks
      let v ← firm.fit.kept good val1 s3
      let s4 := alloc.vec.Vec.deref v
      let mask ←
        firm.fit.read terms1 ring 1#usize val1 s4 (firm.fit.At.Slot 0#usize)
      let i2 ← lift (first &&& val1)
      let i3 ← lift (~~~ i2)
      let i4 ← lift (holders &&& i3)
      ok (some { off := i4, key, mask })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        firm.sketch.Opened residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      firm.sketch.Opened residual

/-- [seed_engine::firm::sketch::certificate]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.certificate
  (pair : Std.U32) (on : Array Std.U8 64#usize) (claim : firm.spot.Signed)
  (points : Slice firm.spot.Signed) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 2#u8 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← lift (core.num.U32.to_le_bytes pair)
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let s1 ← lift (Array.to_slice on)
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1
  let ret3 ← firm.spot.Signed.put claim ret2
  firm.spot.Signed.put_all points ret3

/-- [seed_engine::firm::sketch::signers]: loop body 0:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.sketch.signers_loop.body
  (terms1 : keys.Terms) (roster : firm.claims.Roster)
  (on : Array Std.U8 64#usize) (list : Slice firm.spot.Signed)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) (holders : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.U32)
    (core.result.Result (Std.U32 × Bool) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (holders, good)))
  | some i =>
    let s ← Slice.index_usize list i
    if s.by >= terms1.n
    then ok (done (core.result.Result.Err Abort.Malformed))
    else
      let s1 ← Slice.index_usize list i
      let i1 ← holders >>> s1.by
      if i1 != 0#u32
      then ok (done (core.result.Result.Err Abort.Malformed))
      else
        let s2 ← Slice.index_usize list i
        let i2 ← 1#u32 <<< s2.by
        let holders1 ← lift (holders ||| i2)
        if good
        then
          let s3 ← Slice.index_usize list i
          let s4 ← Slice.index_usize list i
          let s5 := alloc.vec.Vec.deref s4.values
          let s6 ← Slice.index_usize list i
          let s7 := alloc.vec.Vec.deref s6.signature
          let good1 ←
            firm.claims.Roster.holds roster firm.claims.Tag.Point s3.by on s5
              s7
          ok (cont (iter1, good1, holders1))
        else ok (cont (iter1, false, holders1))

/-- [seed_engine::firm::sketch::signers]: loop 0:
    Source: 'seed-engine/src/firm/sketch.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.sketch.signers_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (roster : firm.claims.Roster) (on : Array Std.U8 64#usize)
  (list : Slice firm.spot.Signed) (good : Bool) (holders : Std.U32) :
  Result (core.result.Result (Std.U32 × Bool) Abort)
  := do
  loop
    (fun (iter1, good1, holders1) => firm.sketch.signers_loop.body terms1
      roster on list iter1 good1 holders1)
    (iter, good, holders)

/-- [seed_engine::firm::sketch::signers]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.signers
  (terms1 : keys.Terms) (roster : firm.claims.Roster)
  (on : Array Std.U8 64#usize) (list : Slice firm.spot.Signed) (good : Bool) :
  Result (core.result.Result (Std.U32 × Bool) Abort)
  := do
  let i := Slice.len list
  firm.sketch.signers_loop { start := 0#usize, «end» := i } terms1 roster on
    list good 0#u32

/-- [seed_engine::firm::sketch::sketched]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.sketched
  (terms1 : keys.Terms) (roster : firm.claims.Roster) (pair : Std.U32)
  (on : Array Std.U8 64#usize) (claim : firm.spot.Signed) :
  Result Bool
  := do
  let i ← core.num.U32.count_ones pair
  let (claim1, good) ←
    if i = 2#u32
    then
      do
      let b : Bool ←
        if claim.by < terms1.n
        then
          do
          let i1 ← pair >>> claim.by
          let i2 ← lift (i1 &&& 1#u32)
          ok (i2 = 1#u32)
        else ok false
      ok (claim, b)
    else ok (claim, false)
  if good
  then
    let s := alloc.vec.Vec.deref claim1.values
    let s1 := alloc.vec.Vec.deref claim1.signature
    firm.claims.Roster.holds roster firm.claims.Tag.Sketch claim1.by on s s1
  else ok false

/-- [seed_engine::firm::sketch::judge]:
    Source: 'seed-engine/src/firm/sketch.rs' -/
def _root_.seed_engine.firm.sketch.judge
  (terms1 : keys.Terms) (roster : firm.claims.Roster) (ring : program.Ring)
  (b : Slice Std.U8) :
  Result (core.result.Result (Std.U32 × (Array Std.U8 64#usize) ×
    firm.spot.Signed × firm.sketch.Opened) Abort)
  := do
  let len ← program.Ring.bytes ring 1#usize
  let on := Array.repeat 64#usize 0#u8
  let i ← 70#usize + len
  let «end» ← i + firm.claims.SIGNATURE_BYTES
  let i1 := Slice.len b
  if i1 < «end»
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← Slice.index_usize b 0#usize
    if i2 != 2#u8
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut on)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 5#usize, «end» := 69#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let i3 ← Slice.index_usize b 1#usize
      let i4 ← Slice.index_usize b 2#usize
      let i5 ← Slice.index_usize b 3#usize
      let i6 ← Slice.index_usize b 4#usize
      let pair ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i3, i4, i5, i6 ]))
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 69#usize, «end» }
      let r ← firm.spot.Signed.list s3 len
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (claim, _) ← alloc.vec.Vec.remove Global val 0#usize
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := «end» }
        let i7 ← 32#usize + len
        let r1 ← firm.spot.Signed.list s4 i7
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let on1 := to_slice_mut_back s2
          let s5 := alloc.vec.Vec.deref val1
          let b1 ← firm.sketch.sketched terms1 roster pair on1 claim
          let r2 ← firm.sketch.signers terms1 roster on1 s5 b1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (holders, good) := val2
            let s6 := alloc.vec.Vec.deref val1
            let v ← firm.spot.Signed.impl.values s6
            let s7 := alloc.vec.Vec.deref v
            let o ← firm.sketch.open terms1 ring holders s7
            match o with
            | none => ok (core.result.Result.Err Abort.Test)
            | some opened =>
              if good
              then ok (core.result.Result.Ok (pair, on1, claim, opened))
              else ok (core.result.Result.Err Abort.Test)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.U32 × (Array Std.U8 64#usize) × firm.spot.Signed ×
              firm.sketch.Opened) (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.U32 × (Array Std.U8 64#usize) × firm.spot.Signed ×
            firm.sketch.Opened) (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.U32 × (Array Std.U8 64#usize) × firm.spot.Signed ×
          firm.sketch.Opened) (core.convert.FromSame Abort) residual

end seed_engine
