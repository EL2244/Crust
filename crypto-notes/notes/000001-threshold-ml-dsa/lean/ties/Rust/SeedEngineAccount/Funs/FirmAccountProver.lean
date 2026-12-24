-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.CheckProve
import Rust.SeedEngineAccount.Funs.FirmAccount
import Rust.SeedEngineAccount.Funs.FirmAccountForms
import Rust.SeedEngineAccount.Funs.FirmAccountShape
import Rust.SeedEngineAccount.Funs.FirmAccountSheet
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::prover::signed]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.signed
  (roster : firm.claims.Roster) (kid : Array Std.U8 64#usize)
  (case : Slice Std.U8) (tail : Slice Std.U8) :
  Result (core.result.Result (Std.Usize × (Array Std.U8 64#usize)) Abort)
  := do
  let i := Slice.len tail
  let i1 ← firm.account.shape.HEAD + firm.claims.SIGNATURE_BYTES
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len case
    let i3 ← firm.account.MOST_BYTES
    if i2 > i3
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i4 ← Slice.index_usize tail 0#usize
      let j ← lift (UScalar.cast .Usize i4)
      let i5 := Slice.len tail
      let «end» ← i5 - firm.claims.SIGNATURE_BYTES
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) tail 
          { «end» }
      let sm ← firm.account.shape.summary kid case s
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) tail
          { start := «end» }
      let b ←
        firm.claims.Roster.holds roster firm.claims.Tag.Summary j sm s1 s2
      if b
      then ok (core.result.Result.Ok (j, sm))
      else ok (core.result.Result.Err Abort.Test)

/-- [seed_engine::firm::account::prover::step_on]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.step_on
  (before : Array Std.U8 64#usize) (part : Slice Std.U8) (reads : Bool) :
  Result (Array Std.U8 64#usize)
  := do
  if reads
  then firm.account.shape.step before part
  else
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    firm.account.shape.step before s

/-- [seed_engine::firm::account::prover::chain]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.chain_loop.body
  (parts : Slice (Array Std.Usize 7#usize)) (message : Slice Std.U8)
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (h : Array Std.U8 64#usize)
  (all : alloc.vec.Vec (alloc.vec.Vec store.Data))
  (drawn : alloc.vec.Vec mldsa.keccak.Stream) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 64#usize) × (alloc.vec.Vec (alloc.vec.Vec
    store.Data)) × (alloc.vec.Vec mldsa.keccak.Stream) × Std.Usize)
    ((core.result.Result firm.account.prover.Chain Abort) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok { all, drawn }, out))
  | some l =>
    let a ← Slice.index_usize parts l
    let len ← firm.account.shape.bytes a
    let a1 ← Slice.index_usize parts l
    let i ← «at» + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := «at», «end» := i }
    let r ← firm.account.shape.take a1 s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let all1 ← alloc.vec.Vec.push all val
      let i1 ← «at» + len
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := «at», «end» := i1 }
      let i2 ← l + 1#usize
      let i3 := Slice.len parts
      let b : Bool ←
        if i2 < i3
        then ok true
        else do
             let i4 ← firm.rule.THETA
             let b1 ← rule.off without i4
             ok (¬ b1)
      let h1 ← firm.account.prover.step_on h s1 b
      let s2 ← lift (Array.to_slice h1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
      let s3 ← firm.account.shape.coins h1
      let drawn1 ← alloc.vec.Vec.push drawn s3
      let at1 ← «at» + len
      ok (cont (iter1, out1, h1, all1, drawn1, at1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.account.prover.Chain (core.convert.FromSame Abort) residual
      ok (done (r1, out))

/-- [seed_engine::firm::account::prover::chain]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.chain_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Array Std.Usize 7#usize)) (message : Slice Std.U8)
  (without : Std.U64) (out : alloc.vec.Vec Std.U8) (h : Array Std.U8 64#usize)
  (all : alloc.vec.Vec (alloc.vec.Vec store.Data))
  (drawn : alloc.vec.Vec mldsa.keccak.Stream) («at» : Std.Usize) :
  Result ((core.result.Result firm.account.prover.Chain Abort) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, out1, h1, all1, drawn1, at1) =>
      firm.account.prover.chain_loop.body parts message without iter1 out1 h1
      all1 drawn1 at1)
    (iter, out, h, all, drawn, «at»)

/-- [seed_engine::firm::account::prover::chain]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.chain
  (parts : Slice (Array Std.Usize 7#usize)) (message : Slice Std.U8)
  (p : ((Array Std.U8 64#usize) × Std.U64)) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result firm.account.prover.Chain Abort) × (alloc.vec.Vec
    Std.U8))
  := do
  let (h, without) := p
  let i := Slice.len parts
  firm.account.prover.chain_loop { start := 0#usize, «end» := i } parts message
    without out h (alloc.vec.Vec.new (alloc.vec.Vec store.Data))
    (alloc.vec.Vec.new mldsa.keccak.Stream) 0#usize

/-- [seed_engine::firm::account::prover::fold_one]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.fold_one
  (piles : check.prove.Piles) (has : Bool) (ring : Std.Usize)
  (kept : store.Data) (drawn : mldsa.keccak.Stream) :
  Result (Bool × check.prove.Piles × mldsa.keccak.Stream)
  := do
  if has
  then check.prove.Piles.fold piles ring kept drawn
  else ok (true, piles, drawn)

/-- [seed_engine::firm::account::prover::fold]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.fold_loop.body
  (shape : firm.account.shape.Shape) (l : Std.Usize)
  (values : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (piles : check.prove.Piles) (drawn : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.prove.Piles ×
    mldsa.keccak.Stream) ((core.result.Result Unit Abort) × check.prove.Piles ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), piles, drawn))
  | some i =>
    let b ← firm.account.shape.Shape.has shape i l
    let d ← Slice.index_usize values i
    let (b1, piles1, drawn1) ← firm.account.prover.fold_one piles b i d drawn
    if b1
    then ok (cont (iter1, piles1, drawn1))
    else ok (done (core.result.Result.Err Abort.Test, piles1, drawn1))

/-- [seed_engine::firm::account::prover::fold]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.fold_loop
  (iter : core.ops.range.Range Std.Usize) (shape : firm.account.shape.Shape)
  (l : Std.Usize) (piles : check.prove.Piles) (values : Slice store.Data)
  (drawn : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, piles1, drawn1) => firm.account.prover.fold_loop.body shape l
      values iter1 piles1 drawn1)
    (iter, piles, drawn)

/-- [seed_engine::firm::account::prover::fold]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.prover.fold
  (shape : firm.account.shape.Shape) (l : Std.Usize)
  (piles : check.prove.Piles) (values : Slice store.Data)
  (drawn : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles ×
    mldsa.keccak.Stream)
  := do
  firm.account.prover.fold_loop
    { start := 0#usize, «end» := check.prove.COUNT } shape l piles values drawn

/-- [seed_engine::firm::account::prover::fold_all]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.fold_all_loop.body
  (a : Array Std.Usize 7#usize) (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (piles : check.prove.Piles)
  (chain : firm.account.prover.Chain) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.prove.Piles ×
    firm.account.prover.Chain) ((core.result.Result Unit Abort) ×
    check.prove.Piles × firm.account.prover.Chain))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), piles, chain))
  | some l =>
    let i1 ← 1#usize + l
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        store.Data)) chain.all i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        store.Data) v1 { start := 1#usize }
    let i2 ← 1#usize + l
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Stream) chain.drawn i2
    let (r, piles1, s2) ←
      firm.account.prover.fold
        { inputs := a, blocks := a1, levels := i, rings := v } l piles s s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v2 := index_mut_back s2
      ok (cont (iter1, piles1, { chain with drawn := v2 }))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      let v2 := index_mut_back s2
      ok (done (r1, piles1, { chain with drawn := v2 }))

/-- [seed_engine::firm::account::prover::fold_all]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.fold_all_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 7#usize)
  (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (piles : check.prove.Piles)
  (chain : firm.account.prover.Chain) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles ×
    firm.account.prover.Chain)
  := do
  loop
    (fun (iter1, piles1, chain1) => firm.account.prover.fold_all_loop.body a a1
      i v iter1 piles1 chain1)
    (iter, piles, chain)

/-- [seed_engine::firm::account::prover::fold_all]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.prover.fold_all
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (chain : firm.account.prover.Chain) :
  Result ((core.result.Result Unit Abort) × check.prove.Piles ×
    firm.account.prover.Chain)
  := do
  firm.account.prover.fold_all_loop { start := 0#usize, «end» := shape.levels }
    shape.inputs shape.blocks shape.levels shape.rings piles chain

/-- [seed_engine::firm::account::prover::put_ends]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.put_ends_loop.body
  (v : alloc.vec.Vec Std.Usize) (piles : check.prove.Piles)
  (last : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (drawn : mldsa.keccak.Stream) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U8)) (mldsa.keccak.Stream × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (drawn, out))
  | some k1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        k1
    let r ← Array.index_usize check.prove.RINGS i
    let i1 ← 1#usize + i
    let d ← Slice.index_usize last i1
    let out1 ← firm.account.forms.put out r d
    let r1 ← Array.index_usize check.prove.RINGS i
    let i2 ← 1#usize + i
    let d1 ← Slice.index_usize last i2
    let (d2, drawn1) ← check.prove.Piles.delta piles i d1 true drawn
    let out2 ← firm.account.forms.put out1 r1 d2
    ok (cont (iter1, drawn1, out2))

/-- [seed_engine::firm::account::prover::put_ends]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.put_ends_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (piles : check.prove.Piles) (last : Slice store.Data)
  (drawn : mldsa.keccak.Stream) (out : alloc.vec.Vec Std.U8) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, drawn1, out1) => firm.account.prover.put_ends_loop.body v
      piles last iter1 drawn1 out1)
    (iter, drawn, out)

/-- [seed_engine::firm::account::prover::put_ends]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.put_ends
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (last : Slice store.Data) (drawn : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U8) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len shape.rings
  firm.account.prover.put_ends_loop { start := 0#usize, «end» := i }
    shape.rings piles last drawn out

/-- [seed_engine::firm::account::prover::tail_of]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.tail_of
  (kid : Array Std.U8 64#usize) (case : Slice Std.U8)
  (shadow : firm.account.sheet.Sheet) (shape : firm.account.shape.Shape)
  (message : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let st ← firm.account.shape.statement kid case shadow
  let parts ← firm.account.shape.Shape.parts shape
  let i ← firm.account.shape.Shape.tail shape
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let last ← shape.levels + 1#usize
  let a ← firm.account.shape.Shape.head shape shadow.j
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a1 ← firm.account.sheet.Sheet.form shadow
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice st)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 := alloc.vec.Vec.deref parts
  let (r, out4) ←
    firm.account.prover.chain s3 message (st, shadow.without) out3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        store.Data)) val.all 0#usize
    let s4 := alloc.vec.Vec.deref v
    let b ← check.prove.Book.enter shadow.book s4
    let (s5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Stream) val.drawn 0#usize
    let a2 ← firm.account.shape.noughts
    let (piles, s6) ← check.prove.Book.weigh b s5 a2 shadow.without
    let v1 := index_mut_back s6
    let (r1, piles1, chain) ←
      firm.account.prover.fold_all shape piles { val with drawn := v1 }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec store.Data)) chain.all last
      let s7 := alloc.vec.Vec.deref v2
      let (s8, _) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          mldsa.keccak.Stream) chain.drawn last
      let (_, out5) ← firm.account.prover.put_ends shape piles1 s7 s8 out4
      ok (core.result.Result.Ok out5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::account::prover::matched]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.matched
  (keys1 : keys.Keys) (own : firm.account.sheet.Sheet)
  (shadow : firm.account.sheet.Sheet) :
  Result Bool
  := do
  let b ← firm.account.sheet.Sheet.fits own (some keys1)
  let (own1, shadow1, good) ←
    if b
    then
      do
      let (s, b1) ←
        if own.j = keys1.me
        then
          do
          let b2 : Bool ←
            if shadow.j = own.j
            then ok (core.option.Option.is_none shadow.owner)
            else ok false
          ok (shadow, b2)
        else ok (shadow, false)
      ok (own, s, b1)
    else ok (own, shadow, false)
  if good
  then
    let b1 ← check.prove.Book.like own1.book shadow1.book
    if b1
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 own1.named
        shadow1.named
    else ok false
  else ok false

/-- [seed_engine::firm::account::prover::put_lefts]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.put_lefts_loop.body
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← firm.account.shape.Shape.has shape i 0#usize
    if b
    then
      let r ← Array.index_usize check.prove.RINGS i
      let d ← check.prove.Piles.left piles i
      let out1 ← firm.account.forms.put out r d
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::account::prover::put_lefts]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.put_lefts_loop
  (iter : core.ops.range.Range Std.Usize) (shape : firm.account.shape.Shape)
  (piles : check.prove.Piles) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.account.prover.put_lefts_loop.body shape piles
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::prover::put_lefts]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.prover.put_lefts
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  firm.account.prover.put_lefts_loop
    { start := 0#usize, «end» := check.prove.COUNT } shape piles out

/-- [seed_engine::firm::account::prover::level_in]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.level_in
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (p : (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (store.Data × (alloc.vec.Vec Std.U8))
  := do
  let (i, l) := p
  let b ← firm.account.shape.Shape.has shape i l
  if b
  then
    let v ← Array.index_usize shape.blocks i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let values ← check.prove.Piles.values piles i i1
    let r ← Array.index_usize check.prove.RINGS i
    let r1 ← Array.index_usize check.prove.RINGS i
    let d ← firm.account.shape.Shape.kept shape masks i l
    let d1 ← firm.account.forms.minus r1 values d
    let out1 ← firm.account.forms.put out r d1
    ok (values, out1)
  else ok (store.Data.None, out)

/-- [seed_engine::firm::account::prover::level_values]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.level_values_loop.body
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec store.Data)) ((alloc.vec.Vec store.Data) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, out))
  | some i =>
    let (d, out1) ← firm.account.prover.level_in shape piles masks (i, l) out
    let values1 ← alloc.vec.Vec.push values d
    ok (cont (iter1, out1, values1))

/-- [seed_engine::firm::account::prover::level_values]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.level_values_loop
  (iter : core.ops.range.Range Std.Usize) (shape : firm.account.shape.Shape)
  (piles : check.prove.Piles) (masks : Slice store.Data) (l : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (values : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, values1) => firm.account.prover.level_values_loop.body
      shape piles masks l iter1 out1 values1)
    (iter, out, values)

/-- [seed_engine::firm::account::prover::level_values]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.level_values
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (l : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec Std.U8))
  := do
  let values := alloc.vec.Vec.with_capacity store.Data check.prove.COUNT
  firm.account.prover.level_values_loop
    { start := 0#usize, «end» := check.prove.COUNT } shape piles masks l out
    values

/-- [seed_engine::firm::account::prover::level]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.level
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (p : (Std.Usize × (Array Std.U8 64#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) ×
    check.prove.Piles × (alloc.vec.Vec Std.U8))
  := do
  let (l, h) := p
  let «from» := alloc.vec.Vec.len out
  let (values, out1) ← firm.account.prover.level_values shape piles masks l out
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      out1 { start := «from» }
  ct.open_slice core.marker.CopyU8 s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      out1 { start := «from» }
  let h1 ← firm.account.shape.step h s1
  let s2 := alloc.vec.Vec.deref values
  let s3 ← firm.account.shape.coins h1
  let (r, piles1, _) ← firm.account.prover.fold shape l piles s2 s3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok h1, piles1, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
    ok (r1, piles1, out1)

/-- [seed_engine::firm::account::prover::levels]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.levels_loop.body
  (a : Array Std.Usize 7#usize) (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize) (masks : Slice store.Data)
  (iter : core.ops.range.Range Std.Usize) (piles : check.prove.Piles)
  (h : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.prove.Piles ×
    (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) ((core.result.Result
    (Array Std.U8 64#usize) Abort) × check.prove.Piles × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok h, piles, out))
  | some l =>
    let (r, piles1, out1) ←
      firm.account.prover.level
        { inputs := a, blocks := a1, levels := i, rings := v } piles masks (l,
        h) out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, piles1, val, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
      ok (done (r1, piles1, out1))

/-- [seed_engine::firm::account::prover::levels]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.levels_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 7#usize)
  (a1 : Array (alloc.vec.Vec Std.Usize) 6#usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (piles : check.prove.Piles)
  (masks : Slice store.Data) (h : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) ×
    check.prove.Piles × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, piles1, h1, out1) => firm.account.prover.levels_loop.body a a1
      i v masks iter1 piles1 h1 out1)
    (iter, piles, h, out)

/-- [seed_engine::firm::account::prover::levels]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.prover.levels
  (shape : firm.account.shape.Shape) (piles : check.prove.Piles)
  (masks : Slice store.Data) (h : Array Std.U8 64#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) ×
    check.prove.Piles × (alloc.vec.Vec Std.U8))
  := do
  firm.account.prover.levels_loop { start := 0#usize, «end» := shape.levels }
    shape.inputs shape.blocks shape.levels shape.rings piles masks h out

/-- [seed_engine::firm::account::prover::put_inputs]: loop body 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.prover.put_inputs_loop.body
  (inner : Slice store.Data) (masks : Slice store.Data)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← firm.account.shape.INPUTS
    let r ← Array.index_usize a i
    let a1 ← firm.account.shape.INPUTS
    let r1 ← Array.index_usize a1 i
    let d ← Slice.index_usize inner i
    let d1 ← Slice.index_usize masks i
    let d2 ← firm.account.forms.minus r1 d d1
    let out1 ← firm.account.forms.put out r d2
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::prover::put_inputs]: loop 0:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.prover.put_inputs_loop
  (iter : core.ops.range.Range Std.Usize) (inner : Slice store.Data)
  (masks : Slice store.Data) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.account.prover.put_inputs_loop.body inner masks
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::prover::put_inputs]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.put_inputs
  (inner : Slice store.Data) (masks : Slice store.Data)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← 1#usize + check.prove.COUNT
  firm.account.prover.put_inputs_loop { start := 0#usize, «end» := i } inner
    masks out

/-- [seed_engine::firm::account::prover::proved]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.proved
  (signer : firm.claims.Signer) (keys1 : keys.Keys)
  (kid : Array Std.U8 64#usize) (case : Slice Std.U8)
  (own : firm.account.sheet.Sheet) (shadow : firm.account.sheet.Sheet) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    firm.claims.Signer)
  := do
  let r ← firm.account.shape.Shape.of own.book
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← firm.account.prover.matched keys1 own shadow
    if b
    then
      let i := Slice.len case
      let i1 ← firm.account.MOST_BYTES
      if i > i1
      then ok (core.result.Result.Err Abort.Order, signer)
      else
        let st ← firm.account.shape.statement kid case shadow
        let v ← firm.account.shape.Shape.parts val
        let s := alloc.vec.Vec.deref v
        let room ← firm.account.shape.all_bytes s firm.claims.SIGNATURE_BYTES
        let masks ← firm.account.shape.Shape.masks val keys1 own.j st
        let out := alloc.vec.Vec.with_capacity Std.U8 room
        let b1 ← check.prove.Book.add own.book shadow.book
        let inner ← check.prove.Book.inner b1
        let s1 ← lift (Array.to_slice inner)
        let s2 := alloc.vec.Vec.deref masks
        let out1 ← firm.account.prover.put_inputs s1 s2 out
        let s3 ← lift (Array.to_slice inner)
        let b2 ← check.prove.Book.enter b1 s3
        let b3 ← check.prove.Book.holds b2
        if b3
        then
          let s4 := alloc.vec.Vec.deref out1
          ct.open_slice core.marker.CopyU8 s4
          let s5 := alloc.vec.Vec.deref out1
          let h ← firm.account.shape.step st s5
          let s6 := alloc.vec.Vec.deref masks
          let last ← firm.account.shape.lasts val s6
          let s7 ← firm.account.shape.coins h
          let (piles, _) ← check.prove.Book.weigh b2 s7 last own.without
          let s8 := alloc.vec.Vec.deref masks
          let (r1, piles1, out2) ←
            firm.account.prover.levels val piles s8 h out1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let «from» := alloc.vec.Vec.len out2
            let out3 ← firm.account.prover.put_lefts val piles1 out2
            let s9 ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out3
                { start := «from» }
            ct.open_slice core.marker.CopyU8 s9
            let s10 := alloc.vec.Vec.deref out3
            let r2 ← firm.account.prover.tail_of kid case shadow val s10
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s11 := alloc.vec.Vec.deref val1
              let sm ← firm.account.shape.summary kid case s11
              let s12 ← lift (Array.to_slice (Std.Array.empty Std.U8))
              let (v1, signer1) ←
                firm.claims.Signer.sign signer kid firm.claims.Tag.Summary sm
                  s12
              let s13 := alloc.vec.Vec.deref v1
              let out4 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s13
              ok (core.result.Result.Ok out4, signer1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r3, signer)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r2, signer)
        else
          let i2 ← firm.rule.TRUE_ROWS
          let b4 ← rule.off own.without i2
          if b4
          then
            let s4 := alloc.vec.Vec.deref out1
            ct.open_slice core.marker.CopyU8 s4
            let s5 := alloc.vec.Vec.deref out1
            let h ← firm.account.shape.step st s5
            let s6 := alloc.vec.Vec.deref masks
            let last ← firm.account.shape.lasts val s6
            let s7 ← firm.account.shape.coins h
            let (piles, _) ← check.prove.Book.weigh b2 s7 last own.without
            let s8 := alloc.vec.Vec.deref masks
            let (r1, piles1, out2) ←
              firm.account.prover.levels val piles s8 h out1
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let «from» := alloc.vec.Vec.len out2
              let out3 ← firm.account.prover.put_lefts val piles1 out2
              let s9 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out3
                  { start := «from» }
              ct.open_slice core.marker.CopyU8 s9
              let s10 := alloc.vec.Vec.deref out3
              let r2 ← firm.account.prover.tail_of kid case shadow val s10
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let s11 := alloc.vec.Vec.deref val1
                let sm ← firm.account.shape.summary kid case s11
                let s12 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                let (v1, signer1) ←
                  firm.claims.Signer.sign signer kid firm.claims.Tag.Summary sm
                    s12
                let s13 := alloc.vec.Vec.deref v1
                let out4 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s13
                ok (core.result.Result.Ok out4, signer1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r3, signer)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r2, signer)
          else
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) out1
            ok (core.result.Result.Err Abort.Test, signer)
    else ok (core.result.Result.Err Abort.Order, signer)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, signer)

/-- [seed_engine::firm::account::prover::prove]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.prove
  (signer : firm.claims.Signer) (keys1 : keys.Keys)
  (kid : Array Std.U8 64#usize) (case : Slice Std.U8)
  (own : firm.account.sheet.Sheet) (shadow : firm.account.sheet.Sheet) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    firm.claims.Signer)
  := do
  firm.account.prover.proved signer keys1 kid case own shadow

/-- [seed_engine::firm::account::prover::summarize]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.summarize
  (roster : firm.claims.Roster) (kid : Array Std.U8 64#usize)
  (case : Slice Std.U8) (shadow : firm.account.sheet.Sheet)
  (message : Slice Std.U8) :
  Result (core.result.Result firm.account.prover.Account firm.Fault)
  := do
  let r ← firm.account.shape.Shape.of shadow.book
  match r with
  | core.result.Result.Ok shape =>
    let b ← firm.account.sheet.Sheet.fits shadow none
    if b
    then
      let i := Slice.len case
      let i1 ← firm.account.MOST_BYTES
      if i > i1
      then ok (core.result.Result.Err firm.Fault.Order)
      else
        let v ← firm.account.shape.Shape.parts shape
        let s := alloc.vec.Vec.deref v
        let len ← firm.account.shape.all_bytes s 0#usize
        let i2 := Slice.len message
        let i3 ← len + firm.claims.SIGNATURE_BYTES
        if i2 != i3
        then
          let i4 ← 1#u32 <<< shadow.j
          ok (core.result.Result.Err (firm.Fault.Named i4))
        else
          let r1 ← firm.account.prover.tail_of kid case shadow shape message
          match r1 with
          | core.result.Result.Ok tail =>
            let s1 := alloc.vec.Vec.deref tail
            let sm ← firm.account.shape.summary kid case s1
            let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
                { start := len }
            let b1 ←
              firm.claims.Roster.holds roster firm.claims.Tag.Summary 
                shadow.j sm s2 s3
            if b1
            then
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  message { start := len }
              let tail1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tail s4
              let v1 ← firm.account.shape.Shape.impl.rings shape
              ok (core.result.Result.Ok
                { j := shadow.j, rings := v1, summary := sm, tail := tail1 })
            else
              let i4 ← 1#u32 <<< shadow.j
              ok (core.result.Result.Err (firm.Fault.Late i4))
          | core.result.Result.Err a =>
            match a with
            | Abort.Malformed =>
              let i4 ← 1#u32 <<< shadow.j
              ok (core.result.Result.Err (firm.Fault.Named i4))
            | Abort.Order =>
              let i4 ← 1#u32 <<< shadow.j
              ok (core.result.Result.Err (firm.Fault.Late i4))
            | Abort.Used =>
              let i4 ← 1#u32 <<< shadow.j
              ok (core.result.Result.Err (firm.Fault.Late i4))
            | Abort.Test =>
              let i4 ← 1#u32 <<< shadow.j
              ok (core.result.Result.Err (firm.Fault.Late i4))
    else ok (core.result.Result.Err firm.Fault.Order)
  | core.result.Result.Err _ => ok (core.result.Result.Err firm.Fault.Order)

/-- [seed_engine::firm::account::prover::rings]:
    Source: 'seed-engine/src/firm/account/prover.rs' -/
def _root_.seed_engine.firm.account.prover.rings
  (tail : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec program.Ring) Abort)
  := do
  let i := Slice.len tail
  if i < firm.account.shape.HEAD
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize tail 2#usize
    if i1 = 0#u8
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← Slice.index_usize tail 2#usize
      let i3 ← i2 >>> check.prove.COUNT
      if i3 != 0#u8
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i4 ← Slice.index_usize tail 2#usize
        let v ← firm.certificate.marked i4
        ok (core.result.Result.Ok v)

end seed_engine
