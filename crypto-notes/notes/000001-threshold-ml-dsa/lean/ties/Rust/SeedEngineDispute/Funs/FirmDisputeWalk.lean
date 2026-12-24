-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.FirmDisputeAnswer
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeRows
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::dispute::walk::reply]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.reply
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (store1 : store.Store) (place : Std.Usize) :
  Result (Slice T)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps place
  match s.public with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default T
  | some p =>
    let d ← store.Store.public store1 p
    fieldWholeInst.checkBigInst.WholeInst.of d

/-- [seed_engine::firm::dispute::walk::opened]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.opened
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (plan : program.Plan) (store1 : store.Store) (last : program.firm.Last) :
  Result T
  := do
  let i := last.place
  let s ← firm.dispute.walk.reply fieldWholeInst plan store1 i
  Slice.index_usize s 0#usize

/-- [seed_engine::firm::dispute::walk::column]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.column_loop.body
  {T : Type} (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (k1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize claims j
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v k1
    let out1 ← alloc.vec.Vec.push out v1.whole
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::column]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.column_loop
  {T : Type} (iter : core.ops.range.Range Std.Usize)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (k1 : Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.column_loop.body claims k1 iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::column]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.column
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (k1 : Std.Usize)
  :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len claims
  let out := alloc.vec.Vec.with_capacity T i
  let i1 := Slice.len claims
  firm.dispute.walk.column_loop { start := 0#usize, «end» := i1 } claims k1 out

/-- [seed_engine::firm::dispute::walk::total]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.total_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize x i
    let out1 ← fieldWholeInst.checkBigInst.WholeInst.plus out t
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::total]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.total_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) (out : T) :
  Result T
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.total_loop.body fieldWholeInst x
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::total]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.total
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (x : Slice T) :
  Result T
  := do
  let out ←
    fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i := Slice.len x
  firm.dispute.walk.total_loop fieldWholeInst { start := 0#usize, «end» := i }
    x out

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::put]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.put
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) («to» : Std.U32) (kind : Std.Usize)
  (n : Array Std.Usize 5#usize) (wait : firm.dispute.walk.Wait T) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let v ← firm.dispute.asks.Ask.encode { self.ask with kind, n }
  ok (firm.dispute.Next.Ask «to» v,
    { self with ask := { self.ask with kind, n }, asked := «to», wait })

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::pads]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.pads
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan) (place : Std.Usize)
  (lane : Std.Usize) (terms1 : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps place
  firm.dispute.walk.Walk.put fieldWholeInst self s.senders
    firm.dispute.asks.PADS
    (Array.make 5#usize [ place, lane, 0#usize, 0#usize, 0#usize ])
    (firm.dispute.walk.Wait.Pads terms1)

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::everyone]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.everyone
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) :
  Result Std.U32
  := do
  let s := alloc.vec.Vec.deref self.all
  firm.dispute.field.set_of s

/-- [seed_engine::firm::dispute::walk::STUCK]
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.dispute.walk.STUCK : firm.dispute.Next :=
  firm.dispute.Next.End firm.Fault.Order

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::cut]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.Walk.cut_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : alloc.vec.Vec Std.Usize) (claims : Slice T) (constant : T)
  (iter : core.ops.range.Range Std.Usize) (rest : alloc.vec.Vec T)
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    Std.U32) ((alloc.vec.Vec T) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rest, bad))
  | some j =>
    let t ← Slice.index_usize claims j
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.minus t constant
    let rest1 ← alloc.vec.Vec.push rest t1
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) rest1 j
    let b ← fieldWholeInst.is_zero t2
    let i ← lift (UScalar.cast_fromBool .U32 (¬ b))
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i2 ← i <<< i1
    let bad1 ← lift (bad ||| i2)
    ok (cont (iter1, rest1, bad1))

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::cut]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.Walk.cut_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (claims : Slice T) (constant : T) (rest : alloc.vec.Vec T) (bad : Std.U32) :
  Result ((alloc.vec.Vec T) × Std.U32)
  := do
  loop
    (fun (iter1, rest1, bad1) => firm.dispute.walk.Walk.cut_loop.body
      fieldWholeInst v claims constant iter1 rest1 bad1)
    (iter, rest, bad)

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::cut]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.cut
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  (of : Array Std.Usize 3#usize) (claims : Slice T) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  let (o, p, cache1) ←
    firm.dispute.asks.Public.sum fieldWholeInst OuterInst self.public v cache
      outer of
  match o with
  | none => ok (firm.dispute.walk.STUCK, { self with «public» := p }, cache1)
  | some sum =>
    let len ← firm.dispute.sums.Sum.len fieldWholeInst sum
    let i := Slice.len claims
    let (rest, bad) ←
      firm.dispute.walk.Walk.cut_loop fieldWholeInst
        { start := 0#usize, «end» := i } self.all claims sum.constant
        (alloc.vec.Vec.new T) 0#u32
    if len = 0#usize
    then
      ok (firm.dispute.Next.End (firm.Fault.Named bad),
        { self with «public» := p }, cache1)
    else
      let i1 ←
        firm.dispute.walk.Walk.everyone fieldWholeInst
          { self with «public» := p }
      let i2 ← Array.index_usize of 0#usize
      let i3 ← Array.index_usize of 1#usize
      let i4 ← Array.index_usize of 2#usize
      let (n, self1) ←
        firm.dispute.walk.Walk.put fieldWholeInst { self with «public» := p }
          i1 firm.dispute.asks.CUT
          (Array.make 5#usize [ i2, i3, i4, 0#usize, len ])
          (firm.dispute.walk.Wait.Sum rest)
      ok (n, self1, cache1)

/-- [seed_engine::firm::dispute::walk::value]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.value
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (whole : Bool)
  (r : firm.dispute.field.Reader) (answer : Slice Std.U8) :
  Result ((firm.dispute.sums.Value T) × firm.dispute.field.Reader)
  := do
  if whole
  then
    let (t, r1) ← firm.dispute.field.Reader.whole fieldWholeInst r answer
    let v ← firm.dispute.sums.Value.impl.whole fieldWholeInst t
    ok (v, r1)
  else
    let (a, r1) ← firm.dispute.field.Reader.small r answer base
    let v ← firm.dispute.sums.Value.impl.small fieldWholeInst base a
    ok (v, r1)

/-- [seed_engine::firm::dispute::walk::read_one]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.read_one_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (answer : Slice Std.U8) (whole : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (r : firm.dispute.field.Reader)
  (row : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.dispute.field.Reader × (alloc.vec.Vec (firm.dispute.sums.Value T)))
    (firm.dispute.field.Reader × (alloc.vec.Vec (firm.dispute.sums.Value T))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, row))
  | some k1 =>
    let b ← Slice.index_usize whole k1
    let (v, r1) ← firm.dispute.walk.value fieldWholeInst base b r answer
    let row1 ← alloc.vec.Vec.push row v
    ok (cont (iter1, r1, row1))

/-- [seed_engine::firm::dispute::walk::read_one]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.read_one_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (answer : Slice Std.U8) (whole : Slice Bool) (r : firm.dispute.field.Reader)
  (row : alloc.vec.Vec (firm.dispute.sums.Value T)) :
  Result (firm.dispute.field.Reader × (alloc.vec.Vec (firm.dispute.sums.Value
    T)))
  := do
  loop
    (fun (iter1, r1, row1) => firm.dispute.walk.read_one_loop.body
      fieldWholeInst base answer whole iter1 r1 row1)
    (iter, r, row)

/-- [seed_engine::firm::dispute::walk::read_one]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.read_one
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (answer : Slice Std.U8) (whole : Slice Bool)
  :
  Result ((alloc.vec.Vec (firm.dispute.sums.Value T)) × Bool)
  := do
  let r ← firm.dispute.field.Reader.new
  let i := Slice.len whole
  let row := alloc.vec.Vec.with_capacity (firm.dispute.sums.Value T) i
  let i1 := Slice.len whole
  let (r1, row1) ←
    firm.dispute.walk.read_one_loop fieldWholeInst
      { start := 0#usize, «end» := i1 } base answer whole r row
  let b ← firm.dispute.field.Reader.ends r1 answer
  ok (row1, b)

/-- [seed_engine::firm::dispute::walk::bytes]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.bytes
  (answer : Option (alloc.vec.Vec Std.U8)) : Result (Slice Std.U8) := do
  match answer with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default Std.U8
  | some x => ok (alloc.vec.Vec.deref x)

/-- [seed_engine::firm::dispute::walk::named]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.named
  (bad : Std.U32) : Result (core.result.Result Unit firm.dispute.Next) := do
  if bad = 0#u32
  then ok (core.result.Result.Ok ())
  else
    ok (core.result.Result.Err (firm.dispute.Next.End (firm.Fault.Named bad)))

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::read]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.Walk.read_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) (whole : Slice Bool)
  («from» : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (firm.dispute.sums.Value T))) × Std.U32) ((alloc.vec.Vec
    (alloc.vec.Vec (firm.dispute.sums.Value T))) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bad))
  | some j =>
    let o1 ← Slice.index_usize answers j
    let s ← firm.dispute.walk.bytes o1
    let (row, good) ← firm.dispute.walk.read_one fieldWholeInst base s whole
    let i ← lift (UScalar.cast_fromBool .U32 (¬ good))
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «from» j
    let i2 ← i <<< i1
    let bad1 ← lift (bad ||| i2)
    let out1 ← alloc.vec.Vec.push out row
    ok (cont (iter1, out1, bad1))

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::read]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.Walk.read_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) (whole : Slice Bool)
  (out : alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T)))
  (bad : Std.U32) («from» : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T))) ×
    Std.U32)
  := do
  loop
    (fun (iter1, out1, bad1) => firm.dispute.walk.Walk.read_loop.body
      fieldWholeInst base answers whole «from» iter1 out1 bad1)
    (iter, out, bad)

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::read]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.read
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (base : firm.dispute.field.Base)
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) (whole : Slice Bool) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    (firm.dispute.sums.Value T))) firm.dispute.Next)
  := do
  let «from» ← program.members self.asked
  let i := Slice.len answers
  let (out, bad) ←
    firm.dispute.walk.Walk.read_loop fieldWholeInst
      { start := 0#usize, «end» := i } base answers whole (alloc.vec.Vec.new
      (alloc.vec.Vec (firm.dispute.sums.Value T))) 0#u32 «from»
  let r ← firm.dispute.walk.named bad
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec (firm.dispute.sums.Value T)))
      (core.convert.FromSame firm.dispute.Next) residual

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::rows]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.rows
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) («from» : Std.Usize) («to» : Std.Usize)
  (terms1 : alloc.vec.Vec T) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let s := alloc.vec.Vec.deref terms1
  let t ← firm.dispute.walk.total fieldWholeInst s
  let b ← fieldWholeInst.is_zero t
  if b
  then ok (firm.dispute.walk.STUCK, self)
  else
    let i ← «to» - «from»
    if i > 1#usize
    then
      let i1 ← firm.dispute.walk.Walk.everyone fieldWholeInst self
      firm.dispute.walk.Walk.put fieldWholeInst self i1 firm.dispute.asks.ROWS
        (Array.make 5#usize [ «from», «to», 0#usize, 0#usize, 0#usize ])
        (firm.dispute.walk.Wait.Sum terms1)
    else
      let (i1, lane) ←
        firm.dispute.rows.Rows.find fieldWholeInst self.public.rows «from»
      let i2 ← firm.dispute.walk.Walk.everyone fieldWholeInst self
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.public.rows.lines i1
      firm.dispute.walk.Walk.put fieldWholeInst self i2 firm.dispute.asks.ROW
        (Array.make 5#usize [ i3, lane, i1, 0#usize, 0#usize ])
        (firm.dispute.walk.Wait.Term terms1)

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::accounts]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.accounts
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (row : firm.dispute.Basic)
  (claims : alloc.vec.Vec store.Data) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  ok (firm.dispute.Next.Accounts row claims,
    { self with wait := firm.dispute.walk.Wait.Over })

/-- [seed_engine::firm::dispute::walk::basic_row]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.basic_row
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache)
  (w : program.Wire) (lane : Std.Usize) :
  Result (Option (firm.dispute.Basic × program.Ring × (firm.dispute.sums.Value
    T)))
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      v.plan.nodes w
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (program.Wire × program.Public))) cache.shown w
  match o with
  | none =>
    let b ← firm.dispute.sums.basic v.plan w
    if b
    then
      let v1 ←
        firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
          fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
      ok (some (firm.dispute.Basic.Lane w lane, node.ring, v1))
    else ok none
  | some p =>
    let (mask, p1) := p
    let d ← store.Store.public v.store p1
    let less ←
      firm.dispute.sums.Value.of fieldWholeInst base node.ring d node.count
        lane
    ok (some (firm.dispute.Basic.Lane mask lane, node.ring, less))

/-- [seed_engine::firm::dispute::walk::rests]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.rests_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (ring : program.Ring)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (k1 : Std.Usize)
  (less : firm.dispute.sums.Value T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize claims j
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (firm.dispute.sums.Value T)) v k1
    let v2 ← firm.dispute.sums.Value.minus fieldWholeInst v1 base less
    let d ← firm.dispute.sums.Value.data fieldWholeInst v2 base ring
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::dispute::walk::rests]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.rests_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (base : firm.dispute.field.Base)
  (ring : program.Ring)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (k1 : Std.Usize)
  (less : firm.dispute.sums.Value T) (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.dispute.walk.rests_loop.body fieldWholeInst base
      ring claims k1 less iter1 out1)
    (iter, out)

/-- [seed_engine::firm::dispute::walk::rests]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.rests
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (base : firm.dispute.field.Base) (ring : program.Ring)
  (claims : Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) (k1 : Std.Usize)
  (less : firm.dispute.sums.Value T) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i := Slice.len claims
  firm.dispute.walk.rests_loop fieldWholeInst { start := 0#usize, «end» := i }
    base ring claims k1 less (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::descend]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.descend
  {T : Type} {O : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (OuterInst : firm.dispute.Outer O) (self : firm.dispute.walk.Walk T)
  (v : firm.dispute.sums.View) (cache : firm.dispute.sums.Cache) (outer : O)
  («at» : firm.dispute.Read)
  (p : ((Slice (alloc.vec.Vec (firm.dispute.sums.Value T))) × Std.Usize)) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T) ×
    firm.dispute.sums.Cache)
  := do
  let (claims, k1) := p
  let r ← fieldWholeInst.RING
  let base ← firm.dispute.field.Base.of v.plan.terms r
  match «at» with
  | firm.dispute.Read.Lane w lane =>
    let o ← firm.dispute.walk.basic_row fieldWholeInst v cache w lane
    match o with
    | none =>
      let v1 ← firm.dispute.walk.column fieldWholeInst claims k1
      let s := alloc.vec.Vec.deref v1
      firm.dispute.walk.Walk.cut fieldWholeInst OuterInst self v cache outer
        (Array.make 3#usize [ firm.dispute.asks.LANE, w, lane ]) s
    | some t =>
      let (row, ring, less) := t
      let v1 ← firm.dispute.walk.rests fieldWholeInst base ring claims k1 less
      let (n, self1) ←
        firm.dispute.walk.Walk.accounts fieldWholeInst self row v1
      ok (n, self1, cache)
  | firm.dispute.Read.Carried n =>
    let r1 ← fieldWholeInst.SMALL
    let v1 ←
      firm.dispute.sums.Value.Insts.CoreDefaultDefault.default
        fieldWholeInst.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
    let r2 ← fieldWholeInst.SMALL
    let v2 ← firm.dispute.walk.rests fieldWholeInst base r2 claims k1 v1
    let (n1, self1) ←
      firm.dispute.walk.Walk.accounts fieldWholeInst self
        (firm.dispute.Basic.Carried r1 n) v2
    ok (n1, self1, cache)

/-- [seed_engine::firm::dispute::walk::agree]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.agree
  (base : firm.dispute.field.Base) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) (n : Std.Usize) :
  Result Bool
  := do
  let a1 ← firm.dispute.field.Base.sub base a b
  let a2 ← firm.dispute.field.Base.cut base a1 n
  let a3 := Array.repeat 8#usize 0#u64
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a2 a3

/-- [seed_engine::firm::dispute::walk::bits]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.bits (ring : program.Ring) : Result Std.Usize := do
  match ring with
  | program.Ring.Bit => ok 1#usize
  | program.Ring.Residue => ok 1#usize
  | program.Ring.K => ok 1#usize
  | program.Ring.F => ok 1#usize
  | program.Ring.Z n => ok n
  | program.Ring.L _ => ok 1#usize
  | program.Ring.P => ok 1#usize
  | program.Ring.Six => ok 1#usize
  | program.Ring.Short => ok 1#usize
  | program.Ring.P26 => ok 1#usize
  | program.Ring.Large => ok 1#usize
  | program.Ring.Large6 => ok 1#usize

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::quarrel]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.quarrel
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (v : firm.dispute.sums.View)
  (on : Array Std.Usize 3#usize) (two : Std.U32)
  (values : ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))) :
  Result (firm.dispute.Next × (firm.dispute.walk.Walk T))
  := do
  let i ← Array.index_usize on 2#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let o ← firm.dispute.answer.quarrel v s on
  match o with
  | none => ok (firm.dispute.walk.STUCK, self)
  | some q =>
    let i2 ← Array.index_usize on 0#usize
    let i3 ← Array.index_usize on 1#usize
    let i4 ← Array.index_usize on 2#usize
    firm.dispute.walk.Walk.put fieldWholeInst self two firm.dispute.asks.CLAIM
      (Array.make 5#usize [ i2, i3, i4, 0#usize, 0#usize ])
      (firm.dispute.walk.Wait.Claim q values)

/-- [seed_engine::firm::dispute::walk::shift]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.shift
  (plan : program.Plan) (lane : Option program.Wire) : Result Std.Usize := do
  match lane with
  | none => ok 0#usize
  | some w =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes w
    let o ← firm.dispute.field.width n.ring
    match o with
    | none => ok 0#usize
    | some n1 =>
      let i ← program.firm.Plan.firm_bits plan
      let i1 ← program.Plan.held plan n1
      i - i1

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::fit]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.Walk.fit_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (points : Slice T)
  (factor : T) (iter : core.ops.range.Range Std.Usize)
  (scaled : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scaled)
  | some j =>
    let t ← Slice.index_usize points j
    let t1 ← fieldWholeInst.checkBigInst.WholeInst.times factor t
    let scaled1 ← alloc.vec.Vec.push scaled t1
    ok (cont (iter1, scaled1))

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::fit]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.Walk.fit_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (points : Slice T) (factor : T)
  (scaled : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, scaled1) => firm.dispute.walk.Walk.fit_loop.body
      fieldWholeInst points factor iter1 scaled1)
    (iter, scaled)

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::fit]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.fit
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (self : firm.dispute.walk.Walk T) (plan : program.Plan)
  (lane : Option program.Wire) (points : Slice T) :
  Result Bool
  := do
  let r ← fieldWholeInst.RING
  let b ← firm.dispute.field.Base.of plan.terms r
  let i ← firm.dispute.walk.shift plan lane
  let i1 ← 1#u32 <<< i
  let a ← firm.dispute.field.pt i1
  let factor ← fieldWholeInst.small b a
  let i2 := Slice.len points
  let scaled := alloc.vec.Vec.with_capacity T i2
  let i3 := Slice.len points
  let scaled1 ←
    firm.dispute.walk.Walk.fit_loop fieldWholeInst
      { start := 0#usize, «end» := i3 } points factor scaled
  let s := alloc.vec.Vec.deref scaled1
  firm.dispute.field.Curve.fits fieldWholeInst self.curve s

/-- [seed_engine::firm::dispute::walk::{impl core::clone::Clone for seed_engine::firm::dispute::walk::Desk<'a>}::clone]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Desk.Insts.CoreCloneClone.clone
  (self : firm.dispute.walk.Desk) : Result firm.dispute.walk.Desk := do
  ok self

/-- Trait implementation: [seed_engine::firm::dispute::walk::{impl core::clone::Clone for seed_engine::firm::dispute::walk::Desk<'a>}]
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.Desk.Insts.CoreCloneClone : core.clone.Clone
  firm.dispute.walk.Desk := {
  clone := firm.dispute.walk.Desk.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::dispute::walk::{impl core::marker::Copy for seed_engine::firm::dispute::walk::Desk<'a>}]
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[reducible]
def _root_.seed_engine.firm.dispute.walk.Desk.Insts.CoreMarkerCopy : core.marker.Copy
  firm.dispute.walk.Desk := {
  cloneInst := firm.dispute.walk.Desk.Insts.CoreCloneClone
}

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::new]: loop body 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.dispute.walk.Walk.new_loop.body
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T) (t : keys.Terms)
  (i : Std.U32) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec T))) (alloc.vec.Vec (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let v ← firm.dispute.field.at_slots fieldWholeInst t i i1
    let factors1 ← alloc.vec.Vec.push factors v
    ok (cont (iter1, factors1))

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::new]: loop 0:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.dispute.walk.Walk.new_loop
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.U32)
  (all : alloc.vec.Vec Std.Usize) (factors : alloc.vec.Vec (alloc.vec.Vec T)) :
  Result (alloc.vec.Vec (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, factors1) => firm.dispute.walk.Walk.new_loop.body
      fieldWholeInst t i all iter1 factors1)
    (iter, factors)

/-- [seed_engine::firm::dispute::walk::{seed_engine::firm::dispute::walk::Walk<T>}::new]:
    Source: 'seed-engine/src/firm/dispute/walk.rs' -/
def _root_.seed_engine.firm.dispute.walk.Walk.new
  {T : Type} (fieldWholeInst : firm.dispute.field.Whole T)
  (v : firm.dispute.sums.View) (test : Std.Usize) :
  Result ((firm.dispute.walk.Walk T) × firm.dispute.Next)
  := do
  let all ← program.members v.plan.parties.preparers
  let i := alloc.vec.Vec.len all
  let factors ←
    firm.dispute.walk.Walk.new_loop fieldWholeInst
      { start := 0#usize, «end» := i } v.plan.terms v.plan.parties.preparers
      all (alloc.vec.Vec.new (alloc.vec.Vec T))
  let «public» ← firm.dispute.asks.Public.new fieldWholeInst v test
  let curve ←
    firm.dispute.field.Curve.new fieldWholeInst v.plan.terms
      v.plan.parties.preparers
  let i1 ← firm.rule.FIT_ALL
  let b ← rule.off v.without i1
  let curve1 ←
    if b
    then
      do
      let i2 ← 2#usize * v.plan.terms.f
      firm.dispute.field.Curve.among fieldWholeInst curve i2
    else ok curve
  let a := Array.repeat 5#usize 0#usize
  let v1 ←
    firm.dispute.asks.Ask.encode
      { kind := firm.dispute.asks.START, test, n := a }
  ok
    ({
       «public»,
       curve := curve1,
       all,
       factors,
       ask := { kind := firm.dispute.asks.START, test, n := a },
       asked := v.plan.parties.preparers,
       wait := firm.dispute.walk.Wait.Start
     }, firm.dispute.Next.Ask v.plan.parties.preparers v1)

end seed_engine
