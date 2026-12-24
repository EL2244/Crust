-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.CheckProve
import Rust.SeedEngineAccount.Funs.FirmAccountForms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::rows::linear_only]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.linear_only
  (form : Option program.Form) : Result Bool := do
  match form with
  | none => ok false
  | some form1 =>
    let b ← alloc.vec.Vec.is_empty Global form1.products
    if b
    then ok (core.option.Option.is_none form1.star)
    else ok false

/-- [seed_engine::firm::account::rows::all_linear]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.all_linear_loop.body
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some k1 =>
    let (i, _, _) ← Slice.index_usize steps k1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps i
    let b ← firm.account.rows.linear_only s.form
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err Abort.Order))

/-- [seed_engine::firm::account::rows::all_linear]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.all_linear_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) :
  Result (core.result.Result Unit Abort)
  := do
  loop
    (fun iter1 => firm.account.rows.all_linear_loop.body plan steps iter1)
    iter

/-- [seed_engine::firm::account::rows::all_linear]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.all_linear
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len steps
  firm.account.rows.all_linear_loop { start := 0#usize, «end» := i } plan steps

/-- [seed_engine::firm::account::rows::read_by]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.read_by_loop.body
  (steps : Slice program.Step) (d : program.Dot)
  (iter : core.ops.range.Range Std.Usize) (shared : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shared)
  | some i =>
    let s ← Slice.index_usize steps i
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        program.Dot.Insts.CoreCmpPartialEqDot s.inner (some d)
    ok (cont (iter1, shared || b))

/-- [seed_engine::firm::account::rows::read_by]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.read_by_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice program.Step)
  (d : program.Dot) (shared : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, shared1) => firm.account.rows.read_by_loop.body steps d iter1
      shared1)
    (iter, shared)

/-- [seed_engine::firm::account::rows::read_by]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.read_by
  (steps : Slice program.Step) (d : program.Dot) (shared : Bool) :
  Result Bool
  := do
  let i := Slice.len steps
  firm.account.rows.read_by_loop { start := 0#usize, «end» := i } steps d
    shared

/-- [seed_engine::firm::account::rows::split]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.split_loop.body
  (lin : Slice Std.U32) («at» : Std.Usize) («over» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (part : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some l =>
    let i ← «at» + l
    let i1 ← Slice.index_usize lin i
    let i2 ← fp.mul i1 «over»
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        part l
    let part1 := index_mut_back i2
    ok (cont (iter1, part1))

/-- [seed_engine::firm::account::rows::split]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.split_loop
  (iter : core.ops.range.Range Std.Usize) (lin : Slice Std.U32)
  («at» : Std.Usize) («over» : Std.U32) (part : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, part1) => firm.account.rows.split_loop.body lin «at» «over»
      iter1 part1)
    (iter, part)

/-- [seed_engine::firm::account::rows::split]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.split
  (lin : Slice Std.U32) («at» : Std.Usize) (count : Std.Usize) («over» : Std.U32)
  (row : Slice (Option Std.Usize)) :
  Result ((alloc.vec.Vec Std.U32) × (Slice (Option Std.Usize)))
  := do
  let part ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  let part1 ←
    firm.account.rows.split_loop { start := 0#usize, «end» := count } lin «at»
      «over» part
  let i ← «at» + count
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice (Option Std.Usize)) row
      { start := «at», «end» := i }
  let s1 ←
    core.slice.Slice.fill (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) s none
  let row1 := index_mut_back s1
  ok (part1, row1)

/-- [seed_engine::firm::account::rows::end_rows]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.end_rows_loop.body
  (lin : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows fp.P) (row : Slice (Option Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows
    fp.P) × (Slice (Option Std.Usize))) ((check.prove.Rows fp.P) × (Slice
    (Option Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, row))
  | some l =>
    let o1 ← Slice.index_usize row l
    let b := core.option.Option.is_some o1
    if b
    then
      let i ← Slice.index_usize lin l
      let p ← fp.P.embed i
      let (i1, rows1) ←
        check.prove.Rows.row fp.P.Insts.ZeroizeDefaultIsZeroes rows p
      let s ← Slice.update row l (some i1)
      ok (cont (iter1, rows1, s))
    else ok (cont (iter1, rows, row))

/-- [seed_engine::firm::account::rows::end_rows]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.end_rows_loop
  (iter : core.ops.range.Range Std.Usize) (rows : check.prove.Rows fp.P)
  (lin : Slice Std.U32) (row : Slice (Option Std.Usize)) :
  Result ((check.prove.Rows fp.P) × (Slice (Option Std.Usize)))
  := do
  loop
    (fun (iter1, rows1, row1) => firm.account.rows.end_rows_loop.body lin iter1
      rows1 row1)
    (iter, rows, row)

/-- [seed_engine::firm::account::rows::end_rows]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.end_rows
  (rows : check.prove.Rows fp.P) (lin : Slice Std.U32)
  (row : Slice (Option Std.Usize)) :
  Result ((check.prove.Rows fp.P) × (Slice (Option Std.Usize)))
  := do
  let i := Slice.len row
  firm.account.rows.end_rows_loop { start := 0#usize, «end» := i } rows lin row

/-- [seed_engine::firm::account::rows::spend]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.spend_loop.body
  (row : Slice (Option Std.Usize)) (first : Std.Usize) («at» : Std.Usize)
  («from» : Std.Usize) (factor : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (spent : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.U32))) (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spent)
  | some l =>
    let i ← «at» + l
    let o1 ← Slice.index_usize row i
    let i1 ← lift (core.option.Option.unwrap_or o1 first)
    let i2 ← «from» + l
    let spent1 ← alloc.vec.Vec.push spent (i1, i2, factor)
    ok (cont (iter1, spent1))

/-- [seed_engine::firm::account::rows::spend]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.spend_loop
  (iter : core.ops.range.Range Std.Usize)
  (spent : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (row : Slice (Option Std.Usize)) (first : Std.Usize) («at» : Std.Usize)
  («from» : Std.Usize) (factor : Std.U32) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  loop
    (fun (iter1, spent1) => firm.account.rows.spend_loop.body row first «at»
      «from» factor iter1 spent1)
    (iter, spent)

/-- [seed_engine::firm::account::rows::spend]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.spend
  (spent : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (row : Slice (Option Std.Usize)) (first : Std.Usize)
  (t : (Std.Usize × Std.Usize × Std.Usize × Std.U32)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  let («at», len, «from», factor) := t
  firm.account.rows.spend_loop { start := 0#usize, «end» := len } spent row
    first «at» «from» factor

/-- [seed_engine::firm::account::rows::spend_all]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.spend_all_loop.body
  (v : alloc.vec.Vec (Option Std.Usize))
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize × Std.U32))
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (spent : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.U32))) (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spent)
  | some k1 =>
    let s := alloc.vec.Vec.deref v
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.Usize × Std.U32)) v1 k1
    let spent1 ← firm.account.rows.spend spent s first t
    ok (cont (iter1, spent1))

/-- [seed_engine::firm::account::rows::spend_all]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.spend_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (spent : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (v : alloc.vec.Vec (Option Std.Usize))
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize × Std.U32))
  (first : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  loop
    (fun (iter1, spent1) => firm.account.rows.spend_all_loop.body v v1 first
      iter1 spent1)
    (iter, spent)

/-- [seed_engine::firm::account::rows::spend_all]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.spend_all
  (spent : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (shorts : firm.account.rows.Shorts) (first : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  let i := alloc.vec.Vec.len shorts.later
  firm.account.rows.spend_all_loop { start := 0#usize, «end» := i } spent
    shorts.row shorts.later first

/-- [seed_engine::firm::account::rows::find]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.find_loop.body
  (inner : Slice (program.Dot × Std.Usize)) (d : program.Dot)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let (d1, _) ← Slice.index_usize inner i
    let b ← program.Dot.Insts.CoreCmpPartialEqDot.eq d1 d
    if b
    then let (_, i1) ← Slice.index_usize inner i
         ok (done (some i1))
    else ok (cont iter1)

/-- [seed_engine::firm::account::rows::find]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.find_loop
  (iter : core.ops.range.Range Std.Usize)
  (inner : Slice (program.Dot × Std.Usize)) (d : program.Dot) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.account.rows.find_loop.body inner d iter1)
    iter

/-- [seed_engine::firm::account::rows::find]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.find
  (inner : Slice (program.Dot × Std.Usize)) (d : program.Dot) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len inner
  firm.account.rows.find_loop { start := 0#usize, «end» := i } inner d

/-- [seed_engine::firm::account::rows::right_side]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.right_side
  (store1 : store.Store) (d : program.Dot) (reads : Bool) :
  Result (alloc.vec.Vec Std.U32)
  := do
  if reads
  then
    let i ← d.cols * d.inner
    let i1 ← i * d.outer
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) i1
      0#u32
  else
    let d1 ← store.Store.point store1 d.right.wire
    let s ← store.Data.residues d1
    let z ← terms.dot.side s d.right d.cols d
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 (alloc.vec.Vec.new
      Std.U32) s1

/-- [seed_engine::firm::account::rows::star_linear]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.star_linear
  (store1 : store.Store) (linear : Option program.Wire) (count : Std.Usize)
  (factor : Array Std.U64 8#usize) («at» : Std.Usize) (out : check.prove.Star)
  :
  Result check.prove.Star
  := do
  match linear with
  | none => ok out
  | some a =>
    let i ← out.e.m * count
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let part ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) part
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let d ← store.Store.point store1 a
    let s1 ← store.Data.wide d
    let s2 ← gr.add_scaled out.e s s1 factor 17#usize
    let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out.lin)
    let v2 := deref_mut_back1 s2
    let part1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) part1
    let s4 := alloc.vec.Vec.deref v3
    let s5 ← check.prove.lay out.e s3 s4 «at»
    let v4 := deref_mut_back2 s5
    ok { out with lin := v4 }

/-- [seed_engine::firm::account::rows::position]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.position_loop.body
  (wires : Slice program.Wire) (w : program.Wire) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let w1 ← Slice.index_usize wires «at»
  let b ←
    core.cmp.PartialEq.ne.trait_default program.Wire.Insts.CoreCmpPartialEqWire
      w1 w
  if b
  then let at1 ← «at» + 1#usize
       ok (cont at1)
  else ok (done «at»)

/-- [seed_engine::firm::account::rows::position]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.position_loop
  (wires : Slice program.Wire) (w : program.Wire) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => firm.account.rows.position_loop.body wires w at1)
    «at»

/-- [seed_engine::firm::account::rows::position]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.rows.position
  (wires : Slice program.Wire) (w : program.Wire) : Result Std.Usize := do
  firm.account.rows.position_loop wires w 0#usize

/-- [seed_engine::firm::account::rows::star_right]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.star_right
  (store1 : store.Store) (right : program.Wire)
  (wires : alloc.vec.Vec program.Wire)
  (rights : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (Std.Usize × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)))
  := do
  let s := alloc.vec.Vec.deref wires
  let b ←
    core.slice.Slice.contains program.Wire.Insts.CoreCmpPartialEqWire s right
  let (wires1, rights1) ←
    if b
    then ok (wires, rights)
    else
      do
      let wires2 ← alloc.vec.Vec.push wires right
      let d ← store.Store.point store1 right
      let s1 ← store.Data.wide d
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
      let rights2 ← alloc.vec.Vec.push rights v
      ok (wires2, rights2)
  let s1 := alloc.vec.Vec.deref wires1
  let i ← firm.account.rows.position s1 right
  ok (i, wires1, rights1)

/-- [seed_engine::firm::account::rows::run_of]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.run_of_loop.body
  (x : Slice Std.U64) (all : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some c =>
    let i ← c * all
    let i1 ← i + «from»
    let i2 ← c * all
    let i3 ← i2 + «from»
    let i4 ← i3 + len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i1, «end» := i4 }
    let part1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 part s
    ok (cont (iter1, part1))

/-- [seed_engine::firm::account::rows::run_of]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.run_of_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (all : Std.Usize)
  («from» : Std.Usize) (len : Std.Usize) (part : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, part1) => firm.account.rows.run_of_loop.body x all «from» len
      iter1 part1)
    (iter, part)

/-- [seed_engine::firm::account::rows::run_of]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.run_of
  (m : Std.Usize) (x : Slice Std.U64) (all : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← m * len
  let part := alloc.vec.Vec.with_capacity Std.U64 i
  firm.account.rows.run_of_loop { start := 0#usize, «end» := m } x all «from»
    len part

/-- [seed_engine::firm::account::rows::star_left]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.star_left
  (e : small.Small) (x : Slice Std.U64) (p : (Std.Usize × Std.Usize))
  (run1 : Std.Usize) (factor : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (all, len) := p
  let i ← run1 * len
  let part ← firm.account.rows.run_of e.m x all i len
  let i1 ← e.m * len
  let weighed ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weighed)
  let s1 := alloc.vec.Vec.deref part
  let s2 ← gr.add_scaled e s s1 factor 17#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) part
  ok (deref_mut_back s2)

/-- [seed_engine::firm::account::rows::star_lefts]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.star_lefts_loop.body
  (x : Slice Std.U64) (all : Std.Usize) (len : Std.Usize)
  (factor : Array Std.U64 8#usize) («at» : Std.Usize) (number : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : check.prove.Star) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.prove.Star)
    check.prove.Star)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some run1 =>
    let left ← firm.account.rows.star_left out.e x (all, len) run1 factor
    let i ← 256#usize * run1
    let i1 ← «at» + i
    let v ← alloc.vec.Vec.push out.lefts (i1, number, left)
    ok (cont (iter1, { out with lefts := v }))

/-- [seed_engine::firm::account::rows::star_lefts]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.star_lefts_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (all : Std.Usize)
  (len : Std.Usize) (factor : Array Std.U64 8#usize) («at» : Std.Usize)
  (number : Std.Usize) (out : check.prove.Star) :
  Result check.prove.Star
  := do
  loop
    (fun (iter1, out1) => firm.account.rows.star_lefts_loop.body x all len
      factor «at» number iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::rows::star_lefts]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.star_lefts
  (x : Slice Std.U64) (p : (Std.Usize × Std.Usize))
  (factor : Array Std.U64 8#usize) (p1 : (Std.Usize × Std.Usize))
  (out : check.prove.Star) :
  Result check.prove.Star
  := do
  let (all, len) := p
  let («at», number) := p1
  let i ← all / len
  firm.account.rows.star_lefts_loop { start := 0#usize, «end» := i } x all len
    factor «at» number out

/-- [seed_engine::firm::account::rows::doubles]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.doubles_loop.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (factor : Std.U8) (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 ×
    (alloc.vec.Vec k.K)) (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let k1 ← k.K.embed { m := i, low := i1 } factor
    let out1 ← alloc.vec.Vec.push out k1
    let factor1 ← small.Small.double { m := i, low := i1 } factor
    ok (cont (iter1, factor1, out1))

/-- [seed_engine::firm::account::rows::doubles]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.doubles_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (factor : Std.U8) (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, factor1, out1) => firm.account.rows.doubles_loop.body i i1
      iter1 factor1 out1)
    (iter, factor, out)

/-- [seed_engine::firm::account::rows::doubles]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.rows.doubles
  (e : small.Small) (factor : Std.U8) (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  firm.account.rows.doubles_loop { start := 0#usize, «end» := e.m } e.m 
    e.low factor out

/-- [seed_engine::firm::account::rows::entry]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.entry
  (plan : program.Plan) (side : program.View) (outer : Std.Usize)
  (i : Std.Usize) (b : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i1 ← program.Plan.count plan side.wire
  let i2 ← i1 / outer
  let o ← program.View.entry side i b i2
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 ← val * outer
    ok (some i3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [seed_engine::firm::account::rows::bit_term]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.bit_term
  (p : (program.Plan × store.Store)) (p1 : ((Array k.K 8#usize) × Std.Usize))
  (d : program.Dot) (p2 : (Std.Usize × Std.Usize)) (factor : k.K)
  (rows : check.prove.Rows k.K) :
  Result (check.prove.Rows k.K)
  := do
  let (plan, store1) := p
  let (z, m) := p1
  let (lane, t) := p2
  let o ← lane % d.outer
  let cell ← lane / d.outer
  let i ← cell / d.cols
  let left ← firm.account.rows.entry plan d.left d.outer i t
  let i1 ← cell % d.cols
  let o1 ← firm.account.rows.entry plan d.right d.outer i1 t
  match left with
  | none => ok rows
  | some x =>
    match o1 with
    | none => ok rows
    | some y =>
      let d1 ← store.Store.point store1 d.left.wire
      let s ← store.Data.words d1
      let i2 ← x + o
      let x1 ← firm.tally.lift z m s i2
      let d2 ← store.Store.point store1 d.right.wire
      let s1 ← store.Data.words d2
      let i3 ← y + o
      let y1 ← firm.tally.lift z m s1 i3
      let k1 ← k.K.times factor x1
      let (_, rows1) ←
        check.prove.Rows.product k.K.Insts.ZeroizeDefaultIsZeroes rows k1 y1
      ok rows1

/-- [seed_engine::firm::account::rows::bit_terms]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.bit_terms_loop.body
  (m : Std.Usize) (v : program.View) (v1 : program.View) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (lane : Std.Usize)
  (factor : k.K) (plan : program.Plan) (store1 : store.Store)
  (z : Array k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows
    k.K)) (check.prove.Rows k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some t =>
    let rows1 ←
      firm.account.rows.bit_term (plan, store1) (z, m)
        {
          left := v,
          right := v1,
          outer := i,
          rows := i1,
          cols := i2,
          inner := i3
        } (lane, t) factor rows
    ok (cont (iter1, rows1))

/-- [seed_engine::firm::account::rows::bit_terms]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.bit_terms_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (v : program.View)
  (v1 : program.View) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (lane : Std.Usize) (factor : k.K)
  (rows : check.prove.Rows k.K) (plan : program.Plan) (store1 : store.Store)
  (z : Array k.K 8#usize) :
  Result (check.prove.Rows k.K)
  := do
  loop
    (fun (iter1, rows1) => firm.account.rows.bit_terms_loop.body m v v1 i i1 i2
      i3 lane factor plan store1 z iter1 rows1)
    (iter, rows)

/-- [seed_engine::firm::account::rows::bit_terms]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.bit_terms
  (p : (program.Plan × store.Store)) (p1 : ((Array k.K 8#usize) × Std.Usize))
  (d : program.Dot) (lane : Std.Usize) (factor : k.K)
  (rows : check.prove.Rows k.K) :
  Result (check.prove.Rows k.K)
  := do
  let (plan, store1) := p
  let (z, m) := p1
  firm.account.rows.bit_terms_loop { start := 0#usize, «end» := d.inner } m
    d.left d.right d.outer d.rows d.cols d.inner lane factor rows plan store1 z

/-- [seed_engine::firm::account::rows::bit_lanes]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.bit_lanes_loop.body
  (m : Std.Usize) (d : program.Dot) (factors : Slice k.K) (plan : program.Plan)
  (store1 : store.Store) (z : Array k.K 8#usize) («at» : Std.Usize)
  (count : Std.Usize) (points : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : check.prove.Rows k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows
    k.K)) (check.prove.Rows k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some b =>
    let i1 ← b * points
    let lane ← i1 + i
    if «at» <= lane
    then
      let i2 ← «at» + count
      if lane < i2
      then
        let i3 ← lane - «at»
        let k1 ← Slice.index_usize factors b
        let rows1 ←
          firm.account.rows.bit_terms (plan, store1) (z, m) d i3 k1 rows
        ok (cont (iter1, rows1))
      else ok (cont (iter1, rows))
    else ok (cont (iter1, rows))

/-- [seed_engine::firm::account::rows::bit_lanes]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.bit_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (d : program.Dot)
  (factors : Slice k.K) (rows : check.prove.Rows k.K) (plan : program.Plan)
  (store1 : store.Store) (z : Array k.K 8#usize) («at» : Std.Usize)
  (count : Std.Usize) (points : Std.Usize) (i : Std.Usize) :
  Result (check.prove.Rows k.K)
  := do
  loop
    (fun (iter1, rows1) => firm.account.rows.bit_lanes_loop.body m d factors
      plan store1 z «at» count points i iter1 rows1)
    (iter, rows)

/-- [seed_engine::firm::account::rows::bit_lanes]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.bit_lanes
  (p : (program.Plan × store.Store)) (p1 : ((Array k.K 8#usize) × Std.Usize))
  (d : program.Dot) (a : Array Std.Usize 4#usize) (factors : Slice k.K)
  (rows : check.prove.Rows k.K) :
  Result (check.prove.Rows k.K)
  := do
  let (plan, store1) := p
  let (z, m) := p1
  let «at» ← Array.index_usize a 0#usize
  let count ← Array.index_usize a 1#usize
  let points ← Array.index_usize a 2#usize
  let i ← Array.index_usize a 3#usize
  firm.account.rows.bit_lanes_loop { start := 0#usize, «end» := m } m d factors
    rows plan store1 z «at» count points i

/-- [seed_engine::firm::account::rows::bit_place]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.bit_place
  (p : (program.Plan × store.Store)) (p1 : ((Array k.K 8#usize) × Std.Usize))
  (t : (Std.Usize × Std.Usize × Std.Usize)) (p2 : (Std.Usize × Std.Usize))
  (factors : Slice k.K) (rows : check.prove.Rows k.K) :
  Result (check.prove.Rows k.K)
  := do
  let (plan, _) := p
  let (place, _, «at») := t
  let (points, i) := p2
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps place
  match step.dot with
  | none => ok rows
  | some d =>
    firm.account.rows.bit_lanes p p1 d
      (Array.make 4#usize [ «at», step.count, points, i ]) factors rows

/-- [seed_engine::firm::account::rows::bit_places]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.bit_places_loop.body
  (m : Std.Usize) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (points : Std.Usize) (i : Std.Usize) (factors : Slice k.K)
  (plan : program.Plan) (store1 : store.Store) (z : Array k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) (rows : check.prove.Rows k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows
    k.K)) (check.prove.Rows k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k1 =>
    let t ← Slice.index_usize steps k1
    let i1 ← k1 * m
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) factors
        { start := i1 }
    let rows1 ←
      firm.account.rows.bit_place (plan, store1) (z, m) t (points, i) s rows
    ok (cont (iter1, rows1))

/-- [seed_engine::firm::account::rows::bit_places]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.bit_places_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (points : Std.Usize)
  (i : Std.Usize) (factors : Slice k.K) (rows : check.prove.Rows k.K)
  (plan : program.Plan) (store1 : store.Store) (z : Array k.K 8#usize) :
  Result (check.prove.Rows k.K)
  := do
  loop
    (fun (iter1, rows1) => firm.account.rows.bit_places_loop.body m steps
      points i factors plan store1 z iter1 rows1)
    (iter, rows)

/-- [seed_engine::firm::account::rows::bit_places]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.bit_places
  (p : (program.Plan × store.Store)) (p1 : ((Array k.K 8#usize) × Std.Usize))
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (p2 : (Std.Usize × Std.Usize)) (factors : Slice k.K)
  (rows : check.prove.Rows k.K) :
  Result (check.prove.Rows k.K)
  := do
  let (plan, store1) := p
  let (z, m) := p1
  let (points, i) := p2
  let i1 := Slice.len steps
  firm.account.rows.bit_places_loop { start := 0#usize, «end» := i1 } m steps
    points i factors rows plan store1 z

/-- [seed_engine::firm::account::rows::bit_rows]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.bit_rows_loop.body
  (m : Std.Usize) (points : Std.Usize) (lin : Slice Std.U64)
  (plan : program.Plan) (store1 : store.Store) (z : Array k.K 8#usize)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (factors : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (rows : check.prove.Rows k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows
    k.K)) (check.prove.Rows k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let rows1 ←
      firm.account.rows.bit_places (plan, store1) (z, m) steps (points, i)
        factors rows
    let k1 ← firm.tally.lift z m lin i
    let (_, rows2) ←
      check.prove.Rows.row k.K.Insts.ZeroizeDefaultIsZeroes rows1 k1
    ok (cont (iter1, rows2))

/-- [seed_engine::firm::account::rows::bit_rows]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.bit_rows_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (points : Std.Usize)
  (lin : Slice Std.U64) (rows : check.prove.Rows k.K) (plan : program.Plan)
  (store1 : store.Store) (z : Array k.K 8#usize)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (factors : Slice k.K) :
  Result (check.prove.Rows k.K)
  := do
  loop
    (fun (iter1, rows1) => firm.account.rows.bit_rows_loop.body m points lin
      plan store1 z steps factors iter1 rows1)
    (iter, rows)

/-- [seed_engine::firm::account::rows::bit_rows]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.bit_rows
  (p : (program.Plan × store.Store)) (p1 : ((Array k.K 8#usize) × Std.Usize))
  (p2 : ((Slice (Std.Usize × Std.Usize × Std.Usize)) × (Slice k.K)))
  (points : Std.Usize) (lin : Slice Std.U64) (rows : check.prove.Rows k.K) :
  Result (check.prove.Rows k.K)
  := do
  let (plan, store1) := p
  let (z, m) := p1
  let (steps, factors) := p2
  firm.account.rows.bit_rows_loop { start := 0#usize, «end» := points } m
    points lin rows plan store1 z steps factors

/-- [seed_engine::firm::account::rows::gather]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.gather_loop.body
  (rows : Slice Std.U64) (count : Std.Usize) (i : Std.Usize)
  (shift : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let i1 ← c * count
    let i2 ← i1 + i
    let i3 ← Slice.index_usize rows i2
    let i4 ← i3 <<< shift
    let a ← Array.update x c i4
    ok (cont (iter1, a))

/-- [seed_engine::firm::account::rows::gather]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.gather_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 8#usize)
  (rows : Slice Std.U64) (count : Std.Usize) (i : Std.Usize)
  (shift : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, x1) => firm.account.rows.gather_loop.body rows count i shift
      iter1 x1)
    (iter, x)

/-- [seed_engine::firm::account::rows::gather]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.rows.gather
  (x : Array Std.U64 8#usize) (rows : Slice Std.U64) (m : Std.Usize)
  (count : Std.Usize) (i : Std.Usize) (shift : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  firm.account.rows.gather_loop { start := 0#usize, «end» := m } x rows count i
    shift

/-- [seed_engine::firm::account::rows::wide_rows]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.wide_rows_loop.body
  (z : Slice lam.Lam) (rows : Slice Std.U64) (m : Std.Usize)
  (count : Std.Usize) (shift : Std.Usize) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (book : check.prove.Rows lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows
    lam.Lam)) (check.prove.Rows lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done book)
  | some i =>
    let x := Array.repeat 8#usize 0#u64
    let x1 ← firm.account.rows.gather x rows m count i shift
    let l ← lam.Lam.embed z x1 bits
    let (_, book1) ←
      check.prove.Rows.row lam.Lam.Insts.ZeroizeDefaultIsZeroes book l
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) x1
    ok (cont (iter1, book1))

/-- [seed_engine::firm::account::rows::wide_rows]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.wide_rows_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice lam.Lam)
  (rows : Slice Std.U64) (book : check.prove.Rows lam.Lam) (m : Std.Usize)
  (count : Std.Usize) (shift : Std.Usize) (bits : Std.Usize) :
  Result (check.prove.Rows lam.Lam)
  := do
  loop
    (fun (iter1, book1) => firm.account.rows.wide_rows_loop.body z rows m count
      shift bits iter1 book1)
    (iter, book)

/-- [seed_engine::firm::account::rows::wide_rows]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.wide_rows
  (z : Slice lam.Lam) (rows : Slice Std.U64) (a : Array Std.Usize 4#usize)
  (book : check.prove.Rows lam.Lam) :
  Result (check.prove.Rows lam.Lam)
  := do
  let m ← Array.index_usize a 0#usize
  let count ← Array.index_usize a 1#usize
  let shift ← Array.index_usize a 2#usize
  let bits ← Array.index_usize a 3#usize
  firm.account.rows.wide_rows_loop { start := 0#usize, «end» := count } z rows
    book m count shift bits

/-- [seed_engine::firm::account::rows::fresh]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.fresh
  (rings : Slice program.Ring) (i : Std.Usize) : Result Bool := do
  let i1 ← check.prove.COUNT - 1#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice program.Ring))
      check.prove.RINGS { «end» := i1 }
  let r ← Slice.index_usize rings i
  let b ← core.slice.Slice.contains program.Ring.Insts.CoreCmpPartialEqRing s r
  if b
  then
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice program.Ring) rings
        { «end» := i }
    let r1 ← Slice.index_usize rings i
    let b1 ←
      core.slice.Slice.contains program.Ring.Insts.CoreCmpPartialEqRing s1 r1
    ok (¬ b1)
  else ok false

/-- [seed_engine::firm::account::rows::listed]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.listed_loop.body
  (terms1 : keys.Terms) (rings : Slice program.Ring) (ring : program.Ring)
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (asks : alloc.vec.Vec firm.words.Ask) (wanted : alloc.vec.Vec Bool)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    firm.words.Ask) × (alloc.vec.Vec Bool) × Std.Usize) ((alloc.vec.Vec
    firm.words.Ask) × (alloc.vec.Vec Bool) × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (asks, wanted, «at», good))
  | some i =>
    let here ← Slice.index_usize rings i
    let b ← firm.account.rows.fresh rings i
    let a ← program.firm.ask terms1 here 1#usize
    let asks1 ← alloc.vec.Vec.push asks a
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq here ring
    let wanted1 ← alloc.vec.Vec.push wanted b1
    let b2 ← program.Ring.Insts.CoreCmpPartialEqRing.eq here ring
    if b2
    then ok (cont (iter1, good && b, asks1, wanted1, i))
    else ok (cont (iter1, good && b, asks1, wanted1, «at»))

/-- [seed_engine::firm::account::rows::listed]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.listed_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (rings : Slice program.Ring) (ring : program.Ring) (good : Bool)
  (asks : alloc.vec.Vec firm.words.Ask) (wanted : alloc.vec.Vec Bool)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec firm.words.Ask) × (alloc.vec.Vec Bool) × Std.Usize ×
    Bool)
  := do
  loop
    (fun (iter1, good1, asks1, wanted1, at1) =>
      firm.account.rows.listed_loop.body terms1 rings ring iter1 good1 asks1
      wanted1 at1)
    (iter, good, asks, wanted, «at»)

/-- [seed_engine::firm::account::rows::listed]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.listed
  (terms1 : keys.Terms) (rings : Slice program.Ring) (ring : program.Ring)
  (good : Bool) :
  Result ((alloc.vec.Vec firm.words.Ask) × (alloc.vec.Vec Bool) × Std.Usize ×
    Bool)
  := do
  let «at» := Slice.len rings
  let i := Slice.len rings
  firm.account.rows.listed_loop { start := 0#usize, «end» := i } terms1 rings
    ring good (alloc.vec.Vec.new firm.words.Ask) (alloc.vec.Vec.new Bool) «at»

/-- [seed_engine::firm::account::rows::put_marks]: loop body 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.rows.put_marks_loop.body
  (rings : Slice program.Ring) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ← Slice.index_usize rings i
    let i1 ← firm.account.forms.mark r
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::rows::put_marks]: loop 0:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.rows.put_marks_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.account.rows.put_marks_loop.body rings iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::rows::put_marks]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.put_marks
  (rings : Slice program.Ring) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len rings
  firm.account.rows.put_marks_loop { start := 0#usize, «end» := i } rings out

/-- [seed_engine::firm::account::rows::sized]:
    Source: 'seed-engine/src/firm/account/rows.rs' -/
def _root_.seed_engine.firm.account.rows.sized
  (ring : program.Ring) (m : Std.Usize) (count : Std.Usize) (rows : store.Data)
  :
  Result Bool
  := do
  match rows with
  | store.Data.None => ok false
  | store.Data.Words x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
    if b
    then
      let i := alloc.vec.Vec.len x
      let i1 ← core.num.Usize.div_ceil count 64#usize
      let i2 ← m * i1
      ok (i = i2)
    else ok false
  | store.Data.Residues x =>
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Residue
    if b
    then let i := alloc.vec.Vec.len x
         ok (i = count)
    else
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
      if b1
      then let i := alloc.vec.Vec.len x
           ok (i = count)
      else ok false
  | store.Data.K x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.K
    if b
    then let i := alloc.vec.Vec.len x
         ok (i = count)
    else ok false
  | store.Data.F x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.F
    if b
    then let i := alloc.vec.Vec.len x
         ok (i = count)
    else ok false
  | store.Data.Wide x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Large
    if b
    then let i := alloc.vec.Vec.len x
         ok (i = count)
    else ok false
  | store.Data.L x =>
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq ring (program.Ring.L 22#usize)
    if b
    then let i := alloc.vec.Vec.len x
         ok (i = count)
    else ok false
  | store.Data.Six _ => ok false
  | store.Data.P x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P26
    if b
    then let i := alloc.vec.Vec.len x
         ok (i = count)
    else ok false
  | store.Data.Large x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Large6
    if b
    then let i := alloc.vec.Vec.len x
         ok (i = count)
    else ok false

end seed_engine
