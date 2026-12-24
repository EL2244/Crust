-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.CheckProve
import Rust.SeedEngineAccount.Funs.FirmAccountForms
import Rust.SeedEngineAccount.Funs.FirmAccountProver
import Rust.SeedEngineAccount.Funs.FirmAccountShape
import Rust.SeedEngineAccount.Funs.FirmAccountSheet
import Rust.SeedEngineAccount.Funs.FirmProbe
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::holder::summed]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.summed
  (roster : firm.claims.Roster) (kid : Array Std.U8 64#usize)
  (case : Slice Std.U8) (p : ((Slice Std.U8) × Std.Usize)) (without : Std.U64)
  :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let (tail, len) := p
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) tail { «end» := len }
  let sm ← firm.account.shape.summary kid case s
  let i ← firm.rule.SIGNED
  let b ← rule.off without i
  if b
  then ok (core.result.Result.Ok sm)
  else
    let r ← firm.account.prover.signed roster kid case tail
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, a) := val
      ok (core.result.Result.Ok a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::account::holder::veiled]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.veiled
  (value : store.Data) (veil : store.Data) (ring : program.Ring)
  (without : Std.U64) :
  Result store.Data
  := do
  let i ← firm.rule.VEIL
  let b ← rule.off without i
  if b
  then ok value
  else terms.shift value veil ring

/-- [seed_engine::firm::account::holder::put_values]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.put_values_loop.body
  (piles : check.prove.Piles) (without : Std.U64)
  (shape : firm.account.shape.Shape) (rings : Slice program.Ring)
  (listed : Slice store.Data) (veil : Slice store.Data)
  (iter : core.ops.range.Range Std.Usize) (drawn : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, drawn))
  | some k1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        shape.rings k1
    let i1 ← 2#usize * k1
    let d ← Slice.index_usize listed i1
    let (value, drawn1) ← check.prove.Piles.delta piles i d false drawn
    let i2 ← 2#usize * k1
    let i3 ← i2 + 1#usize
    let d1 ← Slice.index_usize listed i3
    let r ← Slice.index_usize rings k1
    let value1 ← terms.shift value d1 r
    let d2 ← Slice.index_usize veil k1
    let r1 ← Slice.index_usize rings k1
    let value2 ← firm.account.holder.veiled value1 d2 r1 without
    let r2 ← Slice.index_usize rings k1
    let out1 ← firm.account.forms.put out r2 value2
    ok (cont (iter1, drawn1, out1))

/-- [seed_engine::firm::account::holder::put_values]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.put_values_loop
  (iter : core.ops.range.Range Std.Usize) (piles : check.prove.Piles)
  (drawn : mldsa.keccak.Stream) (without : Std.U64)
  (shape : firm.account.shape.Shape) (rings : Slice program.Ring)
  (listed : Slice store.Data) (veil : Slice store.Data)
  (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, drawn1, out1) => firm.account.holder.put_values_loop.body
      piles without shape rings listed veil iter1 drawn1 out1)
    (iter, drawn, out)

/-- [seed_engine::firm::account::holder::put_values]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.put_values
  (p : (firm.account.shape.Shape × (Slice program.Ring)))
  (piles : check.prove.Piles) (p1 : ((Slice store.Data) × (Slice store.Data)))
  (drawn : mldsa.keccak.Stream) (without : Std.U64) :
  Result ((alloc.vec.Vec Std.U8) × mldsa.keccak.Stream)
  := do
  let (shape, rings) := p
  let (listed, veil) := p1
  let i ← program.Ring.elements rings
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len rings
  firm.account.holder.put_values_loop { start := 0#usize, «end» := i1 } piles
    drawn without shape rings listed veil out

/-- [seed_engine::firm::account::holder::fold_mask]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.fold_mask
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (p : (Std.Usize × Std.Usize))
  (drawn : mldsa.keccak.Stream) :
  Result (Bool × check.prove.Piles × mldsa.keccak.Stream)
  := do
  let (i, l) := p
  let b ← firm.account.shape.Shape.has shape i l
  if b
  then
    let d ← firm.account.shape.Shape.kept shape masks i l
    check.prove.Piles.fold piles i d drawn
  else ok (true, piles, drawn)

/-- [seed_engine::firm::account::holder::fold_masks]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.fold_masks_loop.body
  (shape : firm.account.shape.Shape) (masks : Slice store.Data) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (piles : check.prove.Piles)
  (drawn : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.prove.Piles ×
    mldsa.keccak.Stream) ((core.result.Result Unit Abort) × check.prove.Piles ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), piles, drawn))
  | some i =>
    let (b, piles1, drawn1) ←
      firm.account.holder.fold_mask shape piles masks (i, l) drawn
    if b
    then ok (cont (iter1, piles1, drawn1))
    else ok (done (core.result.Result.Err Abort.Test, piles1, drawn1))

/-- [seed_engine::firm::account::holder::fold_masks]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.fold_masks_loop
  (iter : core.ops.range.Range Std.Usize) (shape : firm.account.shape.Shape)
  (piles : check.prove.Piles) (masks : Slice store.Data) (l : Std.Usize)
  (drawn : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, piles1, drawn1) => firm.account.holder.fold_masks_loop.body
      shape masks l iter1 piles1 drawn1)
    (iter, piles, drawn)

/-- [seed_engine::firm::account::holder::fold_masks]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.holder.fold_masks
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (l : Std.Usize) (drawn : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles ×
    mldsa.keccak.Stream)
  := do
  firm.account.holder.fold_masks_loop
    { start := 0#usize, «end» := check.prove.COUNT } shape piles masks l drawn

/-- [seed_engine::firm::account::holder::fold_levels]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.fold_levels_loop.body
  (a : Array Std.Usize 7#usize) (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (masks : Slice store.Data)
  (h : Slice (Array Std.U8 64#usize)) (iter : core.ops.range.Range Std.Usize)
  (piles : check.prove.Piles) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.prove.Piles)
    ((core.result.Result Unit Abort) × check.prove.Piles))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), piles))
  | some l =>
    let i1 ← 2#usize + l
    let a2 ← Slice.index_usize h i1
    let s ← firm.account.shape.coins a2
    let (r, piles1, _) ←
      firm.account.holder.fold_masks
        { inputs := a, blocks := a1, levels := i, rings := v } piles masks l s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, piles1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, piles1))

/-- [seed_engine::firm::account::holder::fold_levels]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.fold_levels_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 7#usize)
  (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (piles : check.prove.Piles)
  (masks : Slice store.Data) (h : Slice (Array Std.U8 64#usize)) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles)
  := do
  loop
    (fun (iter1, piles1) => firm.account.holder.fold_levels_loop.body a a1 i v
      masks h iter1 piles1)
    (iter, piles)

/-- [seed_engine::firm::account::holder::fold_levels]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.holder.fold_levels
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (h : Slice (Array Std.U8 64#usize)) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles)
  := do
  firm.account.holder.fold_levels_loop
    { start := 0#usize, «end» := shape.levels } shape.inputs shape.blocks
    shape.levels shape.rings piles masks h

/-- [seed_engine::firm::account::holder::end_in]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.end_in
  (ring : program.Ring) (count : Std.Usize) (tail : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result ((core.result.Result Std.Usize Abort) × (alloc.vec.Vec store.Data))
  := do
  let len ← program.Ring.bytes ring 1#usize
  let i ← count * len
  let i1 ← «at» + i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) tail { start := «at», «end» := i1 }
  let r ← store.Data.decode ring count s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out1 ← alloc.vec.Vec.push out val
    let i2 ← count * len
    let i3 ← «at» + i2
    let i4 ← count + 1#usize
    let i5 ← i4 * len
    let i6 ← «at» + i5
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) tail { start := i3, «end» := i6 }
    let r1 ← store.Data.decode ring 1#usize s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let out2 ← alloc.vec.Vec.push out1 val1
      let i7 ← count + 1#usize
      let i8 ← i7 * len
      let i9 ← «at» + i8
      ok (core.result.Result.Ok i9, out2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame Abort) residual
      ok (r2, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
    ok (r1, out)

/-- [seed_engine::firm::account::holder::ends_in]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.ends_in_loop.body
  (a : Array Std.Usize 7#usize) (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (tail : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec store.Data)) (core.result.Result (alloc.vec.Vec store.Data)
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some k1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        k1
    let r ← Array.index_usize check.prove.RINGS i1
    let b ←
      firm.account.shape.Shape.has
        { inputs := a, blocks := a1, levels := i, rings := v } i1 0#usize
    let i2 ← lift (UScalar.cast_fromBool .Usize b)
    let (r1, out1) ← firm.account.holder.end_in r i2 tail «at» out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, val, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec store.Data) (core.convert.FromSame Abort) residual
      ok (done r2)

/-- [seed_engine::firm::account::holder::ends_in]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.ends_in_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 7#usize)
  (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (tail : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  loop
    (fun (iter1, at1, out1) => firm.account.holder.ends_in_loop.body a a1 i v
      tail iter1 at1 out1)
    (iter, «at», out)

/-- [seed_engine::firm::account::holder::ends_in]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.ends_in
  (shape : firm.account.shape.Shape) (tail : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  let i := alloc.vec.Vec.len shape.rings
  firm.account.holder.ends_in_loop { start := 0#usize, «end» := i }
    shape.inputs shape.blocks shape.levels shape.rings tail «at»
    (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::account::holder::digests]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.digests_loop.body
  (tail : Slice Std.U8) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 64#usize * i
    let i2 ← «from» + i1
    let i3 ← i + 1#usize
    let i4 ← 64#usize * i3
    let i5 ← «from» + i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) tail { start := i2, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::holder::digests]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.digests_loop
  (iter : core.ops.range.Range Std.Usize) (tail : Slice Std.U8)
  («from» : Std.Usize) (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => firm.account.holder.digests_loop.body tail «from»
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::holder::digests]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.digests
  (tail : Slice Std.U8) («from» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      count
  firm.account.holder.digests_loop { start := 0#usize, «end» := count } tail
    «from» out

/-- [seed_engine::firm::account::holder::answered]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.answered
  (roster : firm.claims.Roster) (keys1 : keys.Keys)
  (kid : Array Std.U8 64#usize) (case : Slice Std.U8) (tail : Slice Std.U8)
  (sheet : firm.account.sheet.Sheet) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← firm.account.shape.Shape.of sheet.book
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← firm.account.sheet.Sheet.fits sheet (some keys1)
    if b
    then
      let i := Slice.len tail
      let i1 ← firm.account.shape.Shape.tail val
      let i2 ← i1 + firm.claims.SIGNATURE_BYTES
      if i != i2
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) tail
            { start := 1#usize, «end» := 3#usize }
        let a ← firm.account.shape.Shape.head val 0#usize
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
            { start := 1#usize }
        let b1 ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1
        if b1
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i3 ← firm.account.shape.Shape.tail val
          let r1 ←
            firm.account.holder.summed roster kid case (tail, i3) sheet.without
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i4 ← Slice.index_usize tail 0#usize
            let i5 ← lift (UScalar.cast .Usize i4)
            if i5 != sheet.j
            then ok (core.result.Result.Err Abort.Order)
            else
              if sheet.j = keys1.me
              then ok (core.result.Result.Err Abort.Order)
              else
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) tail
                    { start := 3#usize, «end» := 67#usize }
                let a1 ← firm.account.sheet.Sheet.form sheet
                let b2 ←
                  Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s2
                    a1
                if b2
                then ok (core.result.Result.Err Abort.Order)
                else
                  let i6 ← val.levels + 3#usize
                  let h ← firm.account.holder.digests tail 67#usize i6
                  let i7 := alloc.vec.Vec.len h
                  let i8 ← 64#usize * i7
                  let i9 ← 67#usize + i8
                  let r2 ← firm.account.holder.ends_in val tail i9
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let rings ← firm.account.shape.Shape.impl.rings val
                    let a2 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                        64#usize)) h 0#usize
                    let masks ←
                      firm.account.shape.Shape.masks val keys1 sheet.j a2
                    let s3 := alloc.vec.Vec.deref masks
                    let last ← firm.account.shape.lasts val s3
                    let s4 := alloc.vec.Vec.deref masks
                    let b3 ← check.prove.Book.enter sheet.book s4
                    let a3 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                        64#usize)) h 1#usize
                    let s5 ← firm.account.shape.coins a3
                    let (piles, _) ←
                      check.prove.Book.weigh b3 s5 last sheet.without
                    let s6 := alloc.vec.Vec.deref masks
                    let s7 := alloc.vec.Vec.deref h
                    let (r3, piles1) ←
                      firm.account.holder.fold_levels val piles s6 s7
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let s8 := alloc.vec.Vec.deref rings
                      let veil ← firm.probe.veil keys1 sheet.j val1 s8
                      let i10 ← val.levels + 2#usize
                      let a4 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                          64#usize)) h i10
                      let drawn ← firm.account.shape.coins a4
                      let s9 := alloc.vec.Vec.deref rings
                      let s10 := alloc.vec.Vec.deref val2
                      let s11 := alloc.vec.Vec.deref veil
                      let (out, _) ←
                        firm.account.holder.put_values (val, s9) piles1 (s10,
                          s11) drawn sheet.without
                      let s12 := alloc.vec.Vec.deref out
                      ct.open_slice core.marker.CopyU8 s12
                      ok (core.result.Result.Ok out)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                        residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::account::holder::answer]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.answer
  (roster : firm.claims.Roster) (keys1 : keys.Keys)
  (kid : Array Std.U8 64#usize) (case : Slice Std.U8) (tail : Slice Std.U8)
  (sheet : firm.account.sheet.Sheet) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  firm.account.holder.answered roster keys1 kid case tail sheet

/-- [seed_engine::firm::account::holder::{impl core::clone::Clone for seed_engine::firm::account::holder::Decision}::clone]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Decision.Insts.CoreCloneClone.clone
  (self : firm.account.holder.Decision) :
  Result firm.account.holder.Decision
  := do
  ok self

/-- Trait implementation: [seed_engine::firm::account::holder::{impl core::clone::Clone for seed_engine::firm::account::holder::Decision}]
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.holder.Decision.Insts.CoreCloneClone : core.clone.Clone
  firm.account.holder.Decision := {
  clone := firm.account.holder.Decision.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::account::holder::{impl core::marker::Copy for seed_engine::firm::account::holder::Decision}]
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.holder.Decision.Insts.CoreMarkerCopy : core.marker.Copy
  firm.account.holder.Decision := {
  cloneInst := firm.account.holder.Decision.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::account::holder::{impl core::marker::StructuralPartialEq for seed_engine::firm::account::holder::Decision}]
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.holder.Decision.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.account.holder.Decision := {
}

/-- [seed_engine::firm::account::holder::{impl core::cmp::PartialEq<seed_engine::firm::account::holder::Decision> for seed_engine::firm::account::holder::Decision}::eq]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Decision.Insts.CoreCmpPartialEqDecision.eq
  (self : firm.account.holder.Decision) (other : firm.account.holder.Decision)
  :
  Result Bool
  := do
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool
      self.cleared other.cleared
  if b
  then ok (self.named = other.named)
  else ok false

/-- Trait implementation: [seed_engine::firm::account::holder::{impl core::cmp::PartialEq<seed_engine::firm::account::holder::Decision> for seed_engine::firm::account::holder::Decision}]
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[reducible]
impl_def firm.account.holder.Decision.Insts.CoreCmpPartialEqDecision :
  core.cmp.PartialEq firm.account.holder.Decision firm.account.holder.Decision
  := {
  eq := firm.account.holder.Decision.Insts.CoreCmpPartialEqDecision.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.account.holder.Decision.Insts.CoreCmpPartialEqDecision
}

/-- [seed_engine::firm::account::holder::{impl core::cmp::Eq for seed_engine::firm::account::holder::Decision}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Decision.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.account.holder.Decision) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::account::holder::{impl core::cmp::Eq for seed_engine::firm::account::holder::Decision}]
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.holder.Decision.Insts.CoreCmpEq : core.cmp.Eq
  firm.account.holder.Decision := {
  partialEqInst := firm.account.holder.Decision.Insts.CoreCmpPartialEqDecision
  assert_fields_are_eq :=
    firm.account.holder.Decision.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::account::holder::values]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.values
  (rings : Slice program.Ring) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  let i := Slice.len b
  let i1 ← program.Ring.elements rings
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else firm.tally.each rings b

/-- [seed_engine::firm::account::holder::empty]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.empty_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec store.Data))) (alloc.vec.Vec (alloc.vec.Vec store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out (alloc.vec.Vec.new store.Data)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::holder::empty]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.empty_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec store.Data)) :
  Result (alloc.vec.Vec (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, out1) => firm.account.holder.empty_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::holder::empty]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.empty
  (count : Std.Usize) : Result (alloc.vec.Vec (alloc.vec.Vec store.Data)) := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec store.Data) count
  firm.account.holder.empty_loop { start := 0#usize, «end» := count } out

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::take]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Heard.take
  (self : firm.account.holder.Heard) (n : Std.Usize)
  (rings : Slice program.Ring) (l : Std.Usize) (b : Slice Std.U8) :
  Result firm.account.holder.Heard
  := do
  if l < n
  then
    let i ← lift (self.holders ||| self.named)
    let i1 ← i >>> l
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 0#u32
    then
      let r ← firm.account.holder.values rings b
      match r with
      | core.result.Result.Ok x =>
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec store.Data)) self.by l
        let i3 ← 1#u32 <<< l
        let i4 ← lift (self.holders ||| i3)
        let v := index_mut_back x
        ok { self with «by» := v, holders := i4 }
      | core.result.Result.Err _ =>
        let i3 ← 1#u32 <<< l
        let i4 ← lift (self.named ||| i3)
        ok { self with named := i4 }
    else ok self
  else ok self

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::of]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.Heard.of_loop.body
  (n : Std.Usize) (v : alloc.vec.Vec program.Ring)
  (answers : Slice (Std.Usize × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (out : firm.account.holder.Heard) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.account.holder.Heard) firm.account.holder.Heard)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let (i1, _) ← Slice.index_usize answers i
    let (_, v1) ← Slice.index_usize answers i
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← firm.account.holder.Heard.take out n s i1 s1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::of]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.Heard.of_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (v : alloc.vec.Vec program.Ring)
  (answers : Slice (Std.Usize × (alloc.vec.Vec Std.U8)))
  (out : firm.account.holder.Heard) :
  Result firm.account.holder.Heard
  := do
  loop
    (fun (iter1, out1) => firm.account.holder.Heard.of_loop.body n v answers
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::of]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Heard.of
  (n : Std.Usize) (account : firm.account.prover.Account)
  (answers : Slice (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result firm.account.holder.Heard
  := do
  let holders ← 1#u32 <<< account.j
  let v ← firm.account.holder.empty n
  let i := Slice.len answers
  firm.account.holder.Heard.of_loop { start := 0#usize, «end» := i } n
    account.rings answers { «by» := v, holders, named := 0#u32 }

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::point]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Heard.point
  (self : firm.account.holder.Heard) (account : firm.account.prover.Account)
  (l : Std.Usize) (k1 : Std.Usize) :
  Result store.Data
  := do
  if l = account.j
  then
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Ring)
        account.rings k1
    firm.mirror.zeros r 1#usize 1#usize
  else
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        store.Data)) self.by l
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data) v
        k1
    firm.mirror.copy d

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::points]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.Heard.points_loop.body
  (self : firm.account.holder.Heard) (account : firm.account.prover.Account)
  (list : Slice Std.Usize) (k1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list i
    let d ← firm.account.holder.Heard.point self account i1 k1
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::points]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.Heard.points_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.holder.Heard)
  (account : firm.account.prover.Account) (list : Slice Std.Usize)
  (k1 : Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.account.holder.Heard.points_loop.body self
      account list k1 iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::points]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Heard.points
  (self : firm.account.holder.Heard) (account : firm.account.prover.Account)
  (list : Slice Std.Usize) (k1 : Std.Usize) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i := Slice.len list
  let out := alloc.vec.Vec.with_capacity store.Data i
  let i1 := Slice.len list
  firm.account.holder.Heard.points_loop { start := 0#usize, «end» := i1 } self
    account list k1 out

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::off]: loop body 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.holder.Heard.off_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec store.Data)) (i : Std.U32) (i1 : Std.U32)
  (terms1 : keys.Terms) (i2 : Std.Usize) (v1 : alloc.vec.Vec program.Ring)
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) (Option
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some k1 =>
    let s := alloc.vec.Vec.deref list
    let points ←
      firm.account.holder.Heard.points { «by» := v, holders := i, named := i1 }
        { j := i2, rings := v1, summary := a, tail := v2 } s k1
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Ring)
        v1 k1
    let s1 := alloc.vec.Vec.deref points
    let o1 ← firm.fit.agree terms1 r 1#usize i s1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ← lift (~~~ val)
      let i4 ← lift (i &&& i3)
      let out1 ← lift (out ||| i4)
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Std.U32 residual
      ok (done o2)

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::off]: loop 0:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.holder.Heard.off_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec store.Data)) (i : Std.U32) (i1 : Std.U32)
  (terms1 : keys.Terms) (i2 : Std.Usize) (v1 : alloc.vec.Vec program.Ring)
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (list : alloc.vec.Vec Std.Usize) (out : Std.U32) :
  Result (Option Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.account.holder.Heard.off_loop.body v i i1 terms1
      i2 v1 a v2 list iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::holder::{seed_engine::firm::account::holder::Heard}::off]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.Heard.off
  (self : firm.account.holder.Heard) (terms1 : keys.Terms)
  (account : firm.account.prover.Account) :
  Result (Option Std.U32)
  := do
  let list ← program.members self.holders
  let i := alloc.vec.Vec.len account.rings
  firm.account.holder.Heard.off_loop { start := 0#usize, «end» := i } 
    self.by self.holders self.named terms1 account.j account.rings
    account.summary account.tail list 0#u32

/-- [seed_engine::firm::account::holder::decide]:
    Source: 'seed-engine/src/firm/account/holder.rs' -/
def _root_.seed_engine.firm.account.holder.decide
  (terms1 : keys.Terms) (account : firm.account.prover.Account)
  (answers : Slice (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result firm.account.holder.Decision
  := do
  let heard ← firm.account.holder.Heard.of terms1.n account answers
  let o ← firm.account.holder.Heard.off heard terms1 account
  match o with
  | none => ok { cleared := none, named := heard.named }
  | some off =>
    let i ← off >>> account.j
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (heard.named ||| off)
    ok { cleared := (some (i1 = 0#u32)), named := i2 }

end seed_engine
