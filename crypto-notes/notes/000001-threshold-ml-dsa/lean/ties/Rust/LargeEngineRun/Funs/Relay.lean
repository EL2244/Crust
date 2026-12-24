-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineRun.Types
import Rust.LargeEngineRun.Funs.Run
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::relay::root]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.root_loop.body
  (theta : Std.U64) (iter : core.ops.range.Range Std.Usize) (y : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← lift (core.num.U64.wrapping_mul y y)
    let i2 ← lift (core.num.U64.wrapping_add i1 y)
    let i3 ← lift (core.num.U64.wrapping_sub i2 theta)
    let i4 ← 1#u64 <<< i
    let i5 ← lift (i3 &&& i4)
    let y1 ← lift (y ||| i5)
    ok (cont (iter1, y1))

/-- [large_engine::relay::root]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.root_loop
  (iter : core.ops.range.Range Std.Usize) (theta : Std.U64) (y : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, y1) => relay.root_loop.body theta iter1 y1)
    (iter, y)

/-- [large_engine::relay::root]:
    Source: 'large-engine/src/relay.rs' -/
@[reducible]
def _root_.large_engine.relay.root
  (theta : Std.U64) (parity : Std.U64) (m : Std.Usize) : Result Std.U64 := do
  relay.root_loop { start := 1#usize, «end» := m } theta parity

/-- [large_engine::relay::reader]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.reader
  (terms : points.Terms) (ring : base.Ring) : Result base.Matrix := do
  match ring with
  | base.Ring.Bit =>
    let v ← supply.all_weights base.Bit.Insts.Large_engineBaseBaseU64 terms
    let s := alloc.vec.Vec.deref v
    supply.reader base.Bit.Insts.Large_engineBaseBaseU64 terms s
  | base.Ring.Small =>
    let v ← supply.all_weights base.Small.Insts.Large_engineBaseBaseU32 terms
    let s := alloc.vec.Vec.deref v
    supply.reader base.Small.Insts.Large_engineBaseBaseU32 terms s
  | base.Ring.Wide =>
    let v ← supply.all_weights base.Wide.Insts.Large_engineBaseBaseU64 terms
    let s := alloc.vec.Vec.deref v
    supply.reader base.Wide.Insts.Large_engineBaseBaseU64 terms s
  | base.Ring.Q =>
    let v ← supply.all_weights base.Q.Insts.Large_engineBaseBaseU32 terms
    let s := alloc.vec.Vec.deref v
    supply.reader base.Q.Insts.Large_engineBaseBaseU32 terms s
  | base.Ring.Huge =>
    let v ← supply.all_weights base.Wide.Insts.Large_engineBaseBaseU64 terms
    let s := alloc.vec.Vec.deref v
    supply.reader base.Wide.Insts.Large_engineBaseBaseU64 terms s

/-- [large_engine::relay::tails]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.tails_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (head : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    text.Text)) (core.result.Result (alloc.vec.Vec text.Text)
    seed_engine.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    if i < head
    then ok (done (core.result.Result.Err seed_engine.Abort.Malformed))
    else
      let v1 ← Slice.index_usize messages j
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v1 { start := head }
      let t ← text.Text.of s
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))

/-- [large_engine::relay::tails]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.tails_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (head : Std.Usize)
  (out : alloc.vec.Vec text.Text) :
  Result (core.result.Result (alloc.vec.Vec text.Text) seed_engine.Abort)
  := do
  loop
    (fun (iter1, out1) => relay.tails_loop.body messages head iter1 out1)
    (iter, out)

/-- [large_engine::relay::tails]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.tails
  (messages : Slice (alloc.vec.Vec Std.U8)) (head : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec text.Text) seed_engine.Abort)
  := do
  let i := Slice.len messages
  let out := alloc.vec.Vec.with_capacity text.Text i
  let i1 := Slice.len messages
  relay.tails_loop { start := 0#usize, «end» := i1 } messages head out

/-- [large_engine::relay::all_done]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.all_done_loop.body
  (texts : Slice text.Text) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    seed_engine.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some j =>
    let t ← Slice.index_usize texts j
    let r ← text.Text.done t
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont iter1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done r1)

/-- [large_engine::relay::all_done]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.all_done_loop
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  loop
    (fun iter1 => relay.all_done_loop.body texts iter1)
    iter

/-- [large_engine::relay::all_done]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.all_done
  (texts : Slice text.Text) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let i := Slice.len texts
  relay.all_done_loop { start := 0#usize, «end» := i } texts

/-- [large_engine::relay::take_lists]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.take_lists_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (merge : supply.Merge B Clause0_Clause0_Word) (texts : Slice text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Merge B
    Clause0_Clause0_Word) × (Slice text.Text)) ((core.result.Result Unit
    seed_engine.Abort) × (supply.Merge B Clause0_Clause0_Word) × (Slice
    text.Text)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), merge, texts))
  | some p =>
    let (t, index_mut_back) ← Slice.index_mut_usize texts p
    let (r, merge1, t1) ←
      supply.Merge.take baseHeldInst merge
        { n := i, f := i1, slots := i2, base := i3, numbers := a } p t
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := index_mut_back t1
      ok (cont (iter1, merge1, s))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      let texts1 := index_mut_back t1
      ok (done (r1, merge1, texts1))

/-- [large_engine::relay::take_lists]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.take_lists_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (merge : supply.Merge B Clause0_Clause0_Word)
  (texts : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × (supply.Merge B
    Clause0_Clause0_Word) × (Slice text.Text))
  := do
  loop
    (fun (iter1, merge1, texts1) => relay.take_lists_loop.body baseHeldInst i
      i1 i2 i3 a iter1 merge1 texts1)
    (iter, merge, texts)

/-- [large_engine::relay::take_lists]:
    Source: 'large-engine/src/relay.rs' -/
@[reducible]
def _root_.large_engine.relay.take_lists
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (terms : points.Terms)
  (merge : supply.Merge B Clause0_Clause0_Word) (texts : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × (supply.Merge B
    Clause0_Clause0_Word) × (Slice text.Text))
  := do
  relay.take_lists_loop baseHeldInst { start := 0#usize, «end» := terms.n }
    terms.n terms.f terms.slots terms.base terms.numbers merge texts

/-- [large_engine::relay::take_chosen]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.take_chosen_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i4 : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool) (i5 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (x : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text) ×
    (base.Planes B Clause0_Word)) ((core.result.Result Unit seed_engine.Abort)
    × (Slice text.Text) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), texts, x))
  | some p =>
    let p1 ←
      places.dealt_by
        {
          terms := { n := i, f := i1, slots := i2, base := i3, numbers := a },
          nodes := v,
          steps := v1,
          pools := v2,
          last := i4,
          tests := v3,
          groups := b,
          values := b1
        } i5 p
    let (t, index_mut_back) ← Slice.index_mut_usize texts p
    let (r, t1, x1) ←
      supply.chosen baseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } (p, p1) t x
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := index_mut_back t1
      ok (cont (iter1, s, x1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      let texts1 := index_mut_back t1
      ok (done (r1, texts1, x1))

/-- [large_engine::relay::take_chosen]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.take_chosen_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i4 : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool) (i5 : Std.Usize)
  (texts : Slice text.Text) (x : base.Planes B Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, texts1, x1) => relay.take_chosen_loop.body baseBaseInst i i1
      i2 i3 a v v1 v2 i4 v3 b b1 i5 iter1 texts1 x1)
    (iter, texts, x)

/-- [large_engine::relay::take_chosen]:
    Source: 'large-engine/src/relay.rs' -/
@[reducible]
def _root_.large_engine.relay.take_chosen
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (plan : program.Plan) (i : Std.Usize) (texts : Slice text.Text)
  (x : base.Planes B Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Word))
  := do
  relay.take_chosen_loop baseBaseInst
    { start := 0#usize, «end» := plan.terms.n } plan.terms.n plan.terms.f
    plan.terms.slots plan.terms.base plan.terms.numbers plan.nodes plan.steps
    plan.pools plan.last plan.tests plan.groups plan.values i texts x

/-- [large_engine::relay::add_parity]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.add_parity
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (cover : base.Data) (shifts : base.Planes B Clause0_Word) :
  Result base.Data
  := do
  match cover with
  | base.Data.None => ok base.Data.None
  | base.Data.Bit cover1 =>
    let p ← supply.parity baseBaseInst shifts
    let cover2 ←
      base.Planes.add_scaled base.Bit.Insts.Large_engineBaseBaseU64 cover1 p
        1#u64
    ok (base.Data.Bit cover2)
  | base.Data.Small _ => ok cover
  | base.Data.Wide _ => ok cover
  | base.Data.Q _ => ok cover
  | base.Data.Huge _ => ok cover

/-- [large_engine::relay::settle]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.settle_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (shifts : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (held : Slice base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice base.Data))
    (Slice base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some k =>
    let (d, index_mut_back) ← Slice.index_mut_usize held k
    let d1 ← relay.add_parity baseBaseInst d shifts
    let s := index_mut_back d1
    ok (cont (iter1, s))

/-- [large_engine::relay::settle]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.settle_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (held : Slice base.Data)
  (shifts : base.Planes B Clause0_Word) :
  Result (Slice base.Data)
  := do
  loop
    (fun (iter1, held1) => relay.settle_loop.body baseBaseInst shifts iter1
      held1)
    (iter, held)

/-- [large_engine::relay::settle]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.settle
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (held : Slice base.Data) (shifts : base.Planes B Clause0_Word) (spent : Bool)
  :
  Result (Slice base.Data)
  := do
  let i := Slice.len held
  let held1 ←
    relay.settle_loop baseBaseInst { start := 1#usize, «end» := i } held shifts
  if spent
  then
    let (d, index_mut_back) ← Slice.index_mut_usize held1 0#usize
    let held2 := index_mut_back d
    Slice.update held2 0#usize base.Data.None
  else ok held1

/-- [large_engine::relay::roots]: loop body 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.roots_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (theta : base.Planes B Clause0_Word) (i : Std.Usize) (lanes : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (e : base.Planes base.Bit Std.U64)
  (sizes : Slice Std.Usize) (v1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let s ←
      base.Planes.plane baseBaseInst { planes := i, count := lanes, data := v }
        v1
    let i2 ← baseBaseInst.get s i1
    let s1 ← base.Planes.plane base.Bit.Insts.Large_engineBaseBaseU64 e v1
    let i3 ← base.Bit.Insts.Large_engineBaseBaseU64.get s1 i1
    let i4 ← Slice.index_usize sizes i1
    let y ← relay.root i2 i3 i4
    let (s2, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out v1
    let s3 ← baseBaseInst.put s2 i1 y
    let out1 := plane_mut_back s3
    let (s4, plane_mut_back1) ← base.Planes.plane_mut baseBaseInst out1 v1
    let i5 ← theta.count + i1
    let i6 ← lift (core.num.U64.wrapping_mul y 2#u64)
    let i7 ← lift (~~~ i6)
    let i8 ← base.odd_inverse i7
    let s5 ← baseBaseInst.put s4 i5 i8
    let out2 := plane_mut_back1 s5
    ok (cont (iter1, out2))

/-- [large_engine::relay::roots]: loop 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.roots_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (theta : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (lanes : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (e : base.Planes base.Bit Std.U64) (sizes : Slice Std.Usize)
  (out : base.Planes B Clause0_Word) (v1 : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => relay.roots_loop0_loop0.body baseBaseInst theta i
      lanes v e sizes v1 iter1 out1)
    (iter, out)

/-- [large_engine::relay::roots]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.roots_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (theta : base.Planes B Clause0_Word) (i : Std.Usize) (lanes : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (e : base.Planes base.Bit Std.U64)
  (sizes : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v1 =>
    let out1 ←
      relay.roots_loop0_loop0 baseBaseInst theta
        { start := 0#usize, «end» := theta.count } i lanes v e sizes out v1
    ok (cont (iter1, out1))

/-- [large_engine::relay::roots]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.roots_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (theta : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (lanes : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (e : base.Planes base.Bit Std.U64) (sizes : Slice Std.Usize)
  (out : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => relay.roots_loop0.body baseBaseInst theta i lanes v e
      sizes iter1 out1)
    (iter, out)

/-- [large_engine::relay::roots]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.roots
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (theta : base.Planes B Clause0_Word) (e : base.Planes base.Bit Std.U64)
  (sizes : Slice Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  let i ← 2#usize * theta.count
  let out ← base.Planes.new baseBaseInst theta.planes i
  relay.roots_loop0 baseBaseInst theta
    { start := 0#usize, «end» := theta.planes } theta.planes theta.count
    theta.data e sizes out

/-- [large_engine::relay::seat_reader]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.seat_reader_loop0.body
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some j =>
    let a1 ←
      points.Terms.point baseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } j
    let nodes1 ← alloc.vec.Vec.push nodes a1
    ok (cont (iter1, nodes1))

/-- [large_engine::relay::seat_reader]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.seat_reader_loop0
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, nodes1) => relay.seat_reader_loop0.body baseBaseInst i i1 i2
      i3 a iter1 nodes1)
    (iter, nodes)

/-- [large_engine::relay::seat_reader]: loop body 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.seat_reader_loop1.body
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let a1 ←
      points.Terms.slot baseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } s
    let slots1 ← alloc.vec.Vec.push slots a1
    ok (cont (iter1, slots1))

/-- [large_engine::relay::seat_reader]: loop 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.seat_reader_loop1
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, slots1) => relay.seat_reader_loop1.body baseBaseInst i i1 i2
      i3 a iter1 slots1)
    (iter, slots)

/-- [large_engine::relay::seat_reader]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.seat_reader
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (terms : points.Terms) («to» : program.To) :
  Result base.Matrix
  := do
  let b ← program.To.wide «to»
  if b
  then
    let nodes := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) terms.n
    let nodes1 ←
      relay.seat_reader_loop0 baseBaseInst
        { start := 0#usize, «end» := terms.n } terms.n terms.f terms.slots
        terms.base terms.numbers nodes
    let b1 ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Level
    let i ← if b1
            then ok 1#usize
            else ok terms.slots
    let slots ←
      relay.seat_reader_loop1 baseBaseInst { start := 0#usize, «end» := i }
        terms.n terms.f terms.slots terms.base terms.numbers (alloc.vec.Vec.new
        (Array Std.U64 8#usize))
    let s := alloc.vec.Vec.deref nodes1
    let s1 := alloc.vec.Vec.deref slots
    points.map baseBaseInst s s1
  else
    let v ← supply.all_weights baseBaseInst terms
    let s := alloc.vec.Vec.deref v
    places.seats baseBaseInst terms «to» s

/-- [large_engine::relay::from_traces]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.from_traces_loop.body
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Word)) (alloc.vec.Vec Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let m ← huge.duals
    let i2 ← 8#usize * s
    let p ←
      base.Planes.rows baseBaseInst { planes := i, count := i1, data := v } i2
        8#usize
    let elements ← base.Matrix.times baseBaseInst m p
    let i3 ←
      base.Planes.words baseBaseInst { planes := i, count := i1, data := v }
    let len ← 8#usize * i3
    let i4 ← s * len
    let i5 ← s + 1#usize
    let i6 ← i5 * len
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Word) v { start := i4, «end» := i6 }
    let s2 := alloc.vec.Vec.deref elements.data
    let s3 ←
      core.slice.Slice.copy_from_slice
        baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s1 s2
    let v1 := index_mut_back s3
    ok (cont (iter1, v1))

/-- [large_engine::relay::from_traces]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.from_traces_loop
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) :
  Result (alloc.vec.Vec Clause0_Word)
  := do
  loop
    (fun (iter1, v1) => relay.from_traces_loop.body baseBaseInst i i1 iter1 v1)
    (iter, v)

/-- [large_engine::relay::from_traces]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.from_traces
  {W : Type} {Clause0_Word : Type} (baseBaseInst : base.Base W Clause0_Word)
  (x : base.Planes W Clause0_Word) (wide : Bool) :
  Result (base.Planes W Clause0_Word)
  := do
  let i ← x.planes / 8#usize
  let i1 ← lift (UScalar.cast_fromBool .Usize wide)
  let i2 ← i * i1
  let v ←
    relay.from_traces_loop baseBaseInst { start := 0#usize, «end» := i2 }
      x.planes x.count x.data
  ok { x with data := v }

/-- [large_engine::relay::{large_engine::relay::Relay}::new]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.new_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (readers : alloc.vec.Vec base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Matrix)) (alloc.vec.Vec base.Matrix))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done readers)
  | some r =>
    let r1 ← Array.index_usize base.RINGS r
    let m ←
      relay.reader { n := i, f := i1, slots := i2, base := i3, numbers := a }
        r1
    let readers1 ← alloc.vec.Vec.push readers m
    ok (cont (iter1, readers1))

/-- [large_engine::relay::{large_engine::relay::Relay}::new]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (readers : alloc.vec.Vec base.Matrix) :
  Result (alloc.vec.Vec base.Matrix)
  := do
  loop
    (fun (iter1, readers1) => relay.Relay.new_loop.body i i1 i2 i3 a iter1
      readers1)
    (iter, readers)

/-- [large_engine::relay::{large_engine::relay::Relay}::new]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.new
  (plan : program.Plan) (request : keys.Request) :
  Result (core.result.Result relay.Relay seed_engine.Abort)
  := do
  let i := alloc.vec.Vec.len request.salts
  if i != plan.terms.n
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let s ← lift (Array.to_slice base.RINGS)
    let i1 := Slice.len s
    let readers := alloc.vec.Vec.with_capacity base.Matrix i1
    let s1 ← lift (Array.to_slice base.RINGS)
    let i2 := Slice.len s1
    let readers1 ←
      relay.Relay.new_loop { start := 0#usize, «end» := i2 } plan.terms.n
        plan.terms.f plan.terms.slots plan.terms.base plan.terms.numbers
        readers
    let a ← keys.Request.name request plan
    let f ← supply.Fits.Insts.CoreDefaultDefault.default
    ok (core.result.Result.Ok
      {
        plan,
        view := a,
        round := 0#usize,
        held := (alloc.vec.Vec.new (alloc.vec.Vec base.Data)),
        fits := f,
        readers := readers1,
        stopped := false,
        without := 0#u64
      })

/-- [large_engine::relay::{large_engine::relay::Relay}::ended]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.ended (self : relay.Relay) : Result Bool := do
  if self.stopped
  then ok false
  else let i ← program.Plan.rounds self.plan
       ok (self.round = i)

/-- [large_engine::relay::{large_engine::relay::Relay}::values]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.values_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («at» : Std.Usize) (count : Std.Usize) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (sum : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text) ×
    (base.Planes B Clause0_Word)) ((core.result.Result Unit seed_engine.Abort)
    × (Slice text.Text) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), texts, sum))
  | some i =>
    let v ← i % sum.planes
    let i1 ← i / sum.planes
    let (t, index_mut_back) ← Slice.index_mut_usize texts i1
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst sum v
    let (r, t1, s1) ← text.Text.take baseBaseInst t s «at» count bits
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let sum1 := plane_mut_back s1
      let s2 := index_mut_back t1
      ok (cont (iter1, s2, sum1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      let sum1 := plane_mut_back s1
      let texts1 := index_mut_back t1
      ok (done (r1, texts1, sum1))

/-- [large_engine::relay::{large_engine::relay::Relay}::values]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.values_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (sum : base.Planes B Clause0_Word) («at» : Std.Usize) (count : Std.Usize)
  (bits : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, texts1, sum1) => relay.Relay.values_loop.body baseBaseInst
      «at» count bits iter1 texts1 sum1)
    (iter, texts, sum)

/-- [large_engine::relay::{large_engine::relay::Relay}::values]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.values
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (texts : Slice text.Text) (sum : base.Planes B Clause0_Word)
  (p : (Std.Usize × Std.Usize)) (bits : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Word))
  := do
  let («at», count) := p
  let i := Slice.len texts
  let i1 ← i * sum.planes
  relay.Relay.values_loop baseBaseInst { start := 0#usize, «end» := i1 } texts
    sum «at» count bits

/-- [large_engine::relay::{large_engine::relay::Relay}::points]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.points_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («at» : Std.Usize) (count : Std.Usize) (bits : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (x : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text) ×
    (base.Planes B Clause0_Word)) ((core.result.Result Unit seed_engine.Abort)
    × (Slice text.Text) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), texts, x))
  | some k =>
    let i ← k / w
    let (t, index_mut_back) ← Slice.index_mut_usize texts i
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst x k
    let (r, t1, s1) ← text.Text.take baseBaseInst t s «at» count bits
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let x1 := plane_mut_back s1
      let s2 := index_mut_back t1
      ok (cont (iter1, s2, x1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      let x1 := plane_mut_back s1
      let texts1 := index_mut_back t1
      ok (done (r1, texts1, x1))

/-- [large_engine::relay::{large_engine::relay::Relay}::points]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.points_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (x : base.Planes B Clause0_Word) («at» : Std.Usize) (count : Std.Usize)
  (bits : Std.Usize) (w : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, texts1, x1) => relay.Relay.points_loop.body baseBaseInst «at»
      count bits w iter1 texts1 x1)
    (iter, texts, x)

/-- [large_engine::relay::{large_engine::relay::Relay}::points]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.points
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (texts : Slice text.Text) (x : base.Planes B Clause0_Word)
  (p : (Std.Usize × Std.Usize)) (bits : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Word))
  := do
  let («at», count) := p
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  relay.Relay.points_loop baseBaseInst { start := 0#usize, «end» := x.planes }
    texts x «at» count bits w

/-- [large_engine::relay::{large_engine::relay::Relay}::part]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.part
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (words : program.Words)
  (part : Std.Usize) (count : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      base.Data)) self.held words.pool
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data) v
      part
  let p ← base.seen baseHeldInst d
  base.Planes.part baseHeldInst.BaseInst p words.at count

/-- [large_engine::relay::{large_engine::relay::Relay}::show]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.show
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (stage : places.Stage)
  (p : (Std.Usize × Std.Usize)) (cover : program.Words)
  (texts : Slice text.Text) (out : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    text.Text)
  := do
  let (planes, count) := p
  let r ← baseHeldInst.BaseInst.RING
  let bits ← base.Ring.bits r
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Form
  if b
  then
    let r1 ← baseHeldInst.BaseInst.RING
    let i ← base.Ring.planes r1
    let i1 ← self.plan.terms.n * i
    let sent ← base.Planes.new baseHeldInst.BaseInst i1 count
    let (r2, texts1, sent1) ←
      relay.Relay.points baseHeldInst.BaseInst texts sent (0#usize, count) bits
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let sum ← relay.Relay.part baseHeldInst self cover 0#usize count
      let v ← supply.all_weights baseHeldInst.BaseInst self.plan.terms
      let s := alloc.vec.Vec.deref v
      let m ← points.expand baseHeldInst.BaseInst s self.plan.terms.n
      let sum1 ← base.Matrix.apply baseHeldInst.BaseInst m sent1 sum
      let out1 ← text.Text.put_all baseHeldInst.BaseInst out sum1 bits
      ok (core.result.Result.Ok (), texts1, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r3, texts1, out)
  else
    let sum ← base.Planes.new baseHeldInst.BaseInst planes count
    let (r1, texts1, sum1) ←
      relay.Relay.values baseHeldInst.BaseInst texts sum (0#usize, count) bits
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let out1 ← text.Text.put_all baseHeldInst.BaseInst out sum1 bits
      ok (core.result.Result.Ok (), texts1, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, texts1, out)

/-- [large_engine::relay::{large_engine::relay::Relay}::show_any]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.show_any
  (self : relay.Relay) (stage : places.Stage)
  (p : ((base.Ring × Std.Usize × Std.Usize) × program.Words))
  (texts : Slice text.Text) (out : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    text.Text)
  := do
  let ((ring, planes, count), cover) := p
  match ring with
  | base.Ring.Bit =>
    relay.Relay.show base.Bit.Insts.Large_engineBaseHeldU64 self stage (planes,
      count) cover texts out
  | base.Ring.Small =>
    relay.Relay.show base.Small.Insts.Large_engineBaseHeldU32 self stage
      (planes, count) cover texts out
  | base.Ring.Wide =>
    relay.Relay.show base.Wide.Insts.Large_engineBaseHeldU64 self stage
      (planes, count) cover texts out
  | base.Ring.Q =>
    relay.Relay.show base.Q.Insts.Large_engineBaseHeldU32 self stage (planes,
      count) cover texts out
  | base.Ring.Huge =>
    relay.Relay.show base.Wide.Insts.Large_engineBaseHeldU64 self stage
      (planes, count) cover texts out

/-- [large_engine::relay::{large_engine::relay::Relay}::show_all]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.show_all_loop.body
  (self : relay.Relay) (stage : places.Stage)
  (sizes : Slice (base.Ring × Std.Usize × Std.Usize))
  (covers : Slice program.Words) (iter : core.ops.range.Range Std.Usize)
  (texts : Slice text.Text) (out : text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text) ×
    text.Text) ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text)
    × text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), texts, out))
  | some i =>
    let t ← Slice.index_usize sizes i
    let w ← Slice.index_usize covers i
    let (r, texts1, out1) ← relay.Relay.show_any self stage (t, w) texts out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, texts1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, texts1, out1))

/-- [large_engine::relay::{large_engine::relay::Relay}::show_all]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.show_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (stage : places.Stage) (texts : Slice text.Text) (out : text.Text)
  (sizes : Slice (base.Ring × Std.Usize × Std.Usize))
  (covers : Slice program.Words) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    text.Text)
  := do
  loop
    (fun (iter1, texts1, out1) => relay.Relay.show_all_loop.body self stage
      sizes covers iter1 texts1 out1)
    (iter, texts, out)

/-- [large_engine::relay::{large_engine::relay::Relay}::show_all]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.show_all
  (self : relay.Relay) (stage : places.Stage)
  (p : ((Slice (base.Ring × Std.Usize × Std.Usize)) × (Slice program.Words)))
  (texts : Slice text.Text) (out : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    text.Text)
  := do
  let (sizes, covers) := p
  let i := Slice.len sizes
  relay.Relay.show_all_loop { start := 0#usize, «end» := i } self stage texts
    out sizes covers

/-- [large_engine::relay::{large_engine::relay::Relay}::check]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.check_loop.body
  (v : alloc.vec.Vec program.Test) (iter : core.ops.range.Range Std.Usize)
  (covers : alloc.vec.Vec program.Words) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Words)) (alloc.vec.Vec program.Words))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done covers)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v i
    match t.rows with
    | none => ok (cont (iter1, covers))
    | some rows =>
      let covers1 ← alloc.vec.Vec.push covers rows.cover
      ok (cont (iter1, covers1))

/-- [large_engine::relay::{large_engine::relay::Relay}::check]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.check_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Test)
  (covers : alloc.vec.Vec program.Words) :
  Result (alloc.vec.Vec program.Words)
  := do
  loop
    (fun (iter1, covers1) => relay.Relay.check_loop.body v iter1 covers1)
    (iter, covers)

/-- [large_engine::relay::{large_engine::relay::Relay}::check]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.check
  (self : relay.Relay) (stage : places.Stage) (texts : Slice text.Text)
  (out : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    text.Text)
  := do
  let sizes ← places.shown self.plan stage
  let i := alloc.vec.Vec.len self.plan.tests
  let covers ←
    relay.Relay.check_loop { start := 0#usize, «end» := i } self.plan.tests
      (alloc.vec.Vec.new program.Words)
  let s := alloc.vec.Vec.deref sizes
  let s1 := alloc.vec.Vec.deref covers
  relay.Relay.show_all self stage (s, s1) texts out

/-- [large_engine::relay::{large_engine::relay::Relay}::take_gate]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.take_gate
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (step : program.Step)
  («at» : Std.Usize) (texts : Slice text.Text)
  (sent : base.Planes B Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word))
  := do
  match step.kind with
  | program.Kind.Gate words =>
    if self.plan.values
    then
      let r ← baseHeldInst.BaseInst.RING
      let i ← base.Ring.bits r
      let (r1, texts1, sent1) ←
        relay.Relay.values baseHeldInst.BaseInst texts sent («at», step.count)
          i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec base.Data)) self.held words.pool
        let d ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data)
            v 0#usize
        let x1 ← supply.gather baseHeldInst x «at» d words.at step.count
        ok (core.result.Result.Ok (), texts1, sent1, x1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, texts1, sent1, x)
    else
      let r ← baseHeldInst.BaseInst.RING
      let i ← base.Ring.bits r
      let (r1, texts1, sent1) ←
        relay.Relay.points baseHeldInst.BaseInst texts sent («at», step.count)
          i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec base.Data)) self.held words.pool
        let d ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data)
            v 0#usize
        let x1 ← supply.gather baseHeldInst x «at» d words.at step.count
        ok (core.result.Result.Ok (), texts1, sent1, x1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, texts1, sent1, x)
  | program.Kind.Lift _ _ _ _ _ _ =>
    ok (core.result.Result.Ok (), texts, sent, x)
  | program.Kind.Values _ _ => ok (core.result.Result.Ok (), texts, sent, x)

/-- [large_engine::relay::{large_engine::relay::Relay}::take_gates]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.take_gates_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (sent : base.Planes B Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text) ×
    (base.Planes B Clause0_Clause0_Word) × (base.Planes B Clause0_Clause0_Word)
    × Std.Usize) ((core.result.Result Unit seed_engine.Abort) × (Slice
    text.Text) × (base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), texts, sent, x))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps i1
    let (r, texts1, sent1, x1) ←
      relay.Relay.take_gate baseHeldInst self step «at» texts sent x
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let at1 ← «at» + step.count
      ok (cont (iter1, texts1, sent1, x1, at1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, texts1, sent1, x1))

/-- [large_engine::relay::{large_engine::relay::Relay}::take_gates]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.take_gates_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : relay.Relay) (v : alloc.vec.Vec Std.Usize) (texts : Slice text.Text)
  (sent : base.Planes B Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, texts1, sent1, x1, at1) => relay.Relay.take_gates_loop.body
      baseHeldInst self v iter1 texts1 sent1 x1 at1)
    (iter, texts, sent, x, «at»)

/-- [large_engine::relay::{large_engine::relay::Relay}::take_gates]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.take_gates
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) («class» : places.Class)
  (texts : Slice text.Text) (sent : base.Planes B Clause0_Clause0_Word)
  (x : base.Planes B Clause0_Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (base.Planes B Clause0_Clause0_Word) × (base.Planes B
    Clause0_Clause0_Word))
  := do
  let i := alloc.vec.Vec.len «class».steps
  relay.Relay.take_gates_loop baseHeldInst { start := 0#usize, «end» := i }
    self «class».steps texts sent x 0#usize

/-- [large_engine::relay::{large_engine::relay::Relay}::hand]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.hand
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (p : (program.Shape × Std.Usize))
  (held : Option (base.Planes B Clause0_Clause0_Word))
  (values : base.Planes B Clause0_Clause0_Word) (replies : Slice text.Text) :
  Result (relay.Relay × (Slice text.Text))
  := do
  let (shape, k) := p
  let values1 ← baseHeldInst.hold values
  let values2 ← base.seen baseHeldInst values1
  let i ← self.round + k
  let (_, f, replies1) ←
    supply.hand baseHeldInst.BaseInst self.plan.terms self.fits
      (supply.Kind.Aimed shape, values2.count, i) (held, some values2) replies
  ok ({ self with fits := f }, replies1)

/-- [large_engine::relay::{large_engine::relay::Relay}::gates]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.gates
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) («class» : places.Class)
  (k : Std.Usize) (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let r ← baseHeldInst.BaseInst.RING
  let i := read_discriminant r
  let i1 ← lift (IScalar.hcast .Usize i)
  let read ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Matrix)
      self.readers i1
  let x ← base.Planes.new baseHeldInst.BaseInst read.cols «class».lanes
  let sum ← base.Planes.new baseHeldInst.BaseInst read.rows «class».lanes
  if self.plan.values
  then
    let (r1, texts1, sum1, x1) ←
      relay.Relay.take_gates baseHeldInst self «class» texts sum x
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let sum2 ← base.Matrix.apply baseHeldInst.BaseInst read x1 sum1
      let (self1, replies1) ←
        relay.Relay.hand baseHeldInst self (program.Shape.Lanes, k) (some x1)
          sum2 replies
      ok (core.result.Result.Ok (), self1, texts1, replies1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self, texts1, replies)
  else
    let sent ←
      base.Planes.Insts.CoreCloneClone.clone
        baseHeldInst.BaseInst.coremarkerCopyInst.cloneInst
        baseHeldInst.BaseInst
        baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
        x
    let (r1, texts1, sent1, x1) ←
      relay.Relay.take_gates baseHeldInst self «class» texts sent x
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let sum1 ← base.Matrix.apply baseHeldInst.BaseInst read sent1 sum
      let (self1, replies1) ←
        relay.Relay.hand baseHeldInst self (program.Shape.Lanes, k) (some x1)
          sum1 replies
      ok (core.result.Result.Ok (), self1, texts1, replies1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self, texts1, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::seated]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.seated_loop.body
  {B : Type} {W : Type} {Clause0_Clause0_Word : Type} {Clause1_Clause0_Word :
  Type} (baseHeldInst : base.Held B Clause0_Clause0_Word) (baseHeldInst1 :
  base.Held W Clause1_Clause0_Word) («to» : program.To) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (more : base.Planes W Clause1_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes W
    Clause1_Clause0_Word)) (base.Planes W Clause1_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done more)
  | some i2 =>
    let v1 ← i2 / i1
    let t ← i2 % i1
    let (plane, wire) ← places.seat «to» i1 v1 t
    let (s, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst1.BaseInst more plane
    let s1 ←
      base.Planes.plane baseHeldInst.BaseInst
        { planes := i, count := i1, data := v } v1
    let i3 ← baseHeldInst.BaseInst.get s1 t
    let r ← baseHeldInst.BaseInst.RING
    let i4 ← base.Ring.bits r
    let i5 ← base.mask i4
    let i6 ← lift (i3 &&& i5)
    let s2 ← baseHeldInst1.BaseInst.put s wire i6
    let more1 := plane_mut_back s2
    ok (cont (iter1, more1))

/-- [large_engine::relay::{large_engine::relay::Relay}::seated]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.seated_loop
  {B : Type} {W : Type} {Clause0_Clause0_Word : Type} {Clause1_Clause0_Word :
  Type} (baseHeldInst : base.Held B Clause0_Clause0_Word) (baseHeldInst1 :
  base.Held W Clause1_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : program.To) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Clause0_Word)
  (more : base.Planes W Clause1_Clause0_Word) :
  Result (base.Planes W Clause1_Clause0_Word)
  := do
  loop
    (fun (iter1, more1) => relay.Relay.seated_loop.body baseHeldInst
      baseHeldInst1 «to» i i1 v iter1 more1)
    (iter, more)

/-- [large_engine::relay::{large_engine::relay::Relay}::seated]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.seated
  {B : Type} {W : Type} {Clause0_Clause0_Word : Type} {Clause1_Clause0_Word :
  Type} (baseHeldInst : base.Held B Clause0_Clause0_Word) (baseHeldInst1 :
  base.Held W Clause1_Clause0_Word) (self : relay.Relay)
  (t : (program.To × program.Words × program.Node))
  (sum : base.Planes B Clause0_Clause0_Word) (k : Std.Usize)
  (replies : Slice text.Text) :
  Result (relay.Relay × (Slice text.Text))
  := do
  let («to», words, node) := t
  let x ← relay.Relay.part baseHeldInst1 self words 0#usize node.count
  let read ← relay.seat_reader baseHeldInst1.BaseInst self.plan.terms «to»
  let out ← base.Matrix.times baseHeldInst1.BaseInst read x
  let more ← base.Planes.new baseHeldInst1.BaseInst read.rows node.count
  let i ← sum.planes * sum.count
  let more1 ←
    relay.Relay.seated_loop baseHeldInst baseHeldInst1
      { start := 0#usize, «end» := i } «to» sum.planes sum.count sum.data more
  let b ← program.To.wide «to»
  let more2 ← relay.from_traces baseHeldInst1.BaseInst more1 b
  let out1 ← base.Planes.add_scaled baseHeldInst1.BaseInst out more2 1#u64
  relay.Relay.hand baseHeldInst1 self (node.shape, k) (some x) out1 replies

/-- [large_engine::relay::{large_engine::relay::Relay}::seated_any]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.seated_any
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay)
  (t : (program.To × program.Words × Std.Usize))
  (sum : base.Planes B Clause0_Clause0_Word) (k : Std.Usize)
  (replies : Slice text.Text) :
  Result (relay.Relay × (Slice text.Text))
  := do
  let («to», words, out) := t
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes out
  let node ← program.Node.Insts.CoreCloneClone.clone n
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring base.Ring.Huge
  if b
  then
    relay.Relay.seated baseHeldInst base.Huge.Insts.Large_engineBaseHeldU128
      self («to», words, node) sum k replies
  else
    match node.ring with
    | base.Ring.Bit =>
      relay.Relay.seated baseHeldInst base.Bit.Insts.Large_engineBaseHeldU64
        self («to», words, node) sum k replies
    | base.Ring.Small =>
      relay.Relay.seated baseHeldInst base.Small.Insts.Large_engineBaseHeldU32
        self («to», words, node) sum k replies
    | base.Ring.Wide =>
      relay.Relay.seated baseHeldInst base.Wide.Insts.Large_engineBaseHeldU64
        self («to», words, node) sum k replies
    | base.Ring.Q =>
      relay.Relay.seated baseHeldInst base.Q.Insts.Large_engineBaseHeldU32 self
        («to», words, node) sum k replies
    | base.Ring.Huge =>
      relay.Relay.seated baseHeldInst base.Wide.Insts.Large_engineBaseHeldU64
        self («to», words, node) sum k replies

/-- [large_engine::relay::{large_engine::relay::Relay}::by_values]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.by_values
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay)
  (t : (Std.Usize × program.To × program.Words)) (k : Std.Usize)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let (i, «to», words) := t
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps i
  let i1 ← places.sent self.plan step
  let sum ← base.Planes.new baseHeldInst.BaseInst i1 step.count
  let r ← baseHeldInst.BaseInst.RING
  let i2 ← base.Ring.bits r
  let (r1, texts1, sum1) ←
    relay.Relay.values baseHeldInst.BaseInst texts sum (0#usize, step.count) i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Packed
    if b
    then
      let out := step.out
      let (self1, replies1) ←
        relay.Relay.seated_any baseHeldInst self («to», words, out) sum1 k
          replies
      ok (core.result.Result.Ok (), self1, texts1, replies1)
    else
      let b1 ← program.To.wide «to»
      if b1
      then
        let out := step.out
        let (self1, replies1) ←
          relay.Relay.seated_any baseHeldInst self («to», words, out) sum1 k
            replies
        ok (core.result.Result.Ok (), self1, texts1, replies1)
      else
        let i3 := step.out
        let node ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.plan.nodes i3
        let r2 ← baseHeldInst.BaseInst.RING
        let i4 := read_discriminant r2
        let i5 ← lift (IScalar.hcast .Usize i4)
        let m ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            base.Matrix) self.readers i5
        let first ← base.Matrix.Insts.CoreCloneClone.clone m
        let x ← relay.Relay.part baseHeldInst self words 0#usize node.count
        let i6 ← places.held step
        let first1 ← base.Matrix.keep first i6
        let out ← base.Matrix.times baseHeldInst.BaseInst first1 x
        let (_, out1) ←
          places.carry baseHeldInst.BaseInst «to» sum1 out true 1#u64
        let (self1, replies1) ←
          relay.Relay.hand baseHeldInst self (node.shape, k) (some x) out1
            replies
        ok (core.result.Result.Ok (), self1, texts1, replies1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r2, self, texts1, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::take_square]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.take_square
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay)
  (p : (Std.Usize × (Option program.Words))) (lanes : (Std.Usize × Std.Usize))
  (texts : Slice text.Text) (sent : relay.Sent B Clause0_Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (relay.Sent B Clause0_Clause0_Word))
  := do
  let (m, zero) := p
  match zero with
  | none =>
    let (r, texts1, p1) ←
      relay.Relay.values baseHeldInst.BaseInst texts sent.theta lanes m
    ok (r, texts1, { sent with theta := p1 })
  | some zero1 =>
    let (r, texts1, p1) ←
      relay.Relay.points baseHeldInst.BaseInst texts sent.squares lanes m
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (i, i1) := lanes
      let p2 ← relay.Relay.part baseHeldInst self zero1 0#usize i1
      let p3 ← base.Planes.add_at baseHeldInst.BaseInst sent.theta i p2
      ok (core.result.Result.Ok (), texts1,
        { sent with squares := p1, theta := p3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, texts1, { sent with squares := p1 })

/-- [large_engine::relay::{large_engine::relay::Relay}::take_form]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.take_form
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay)
  (t : (Bool × program.Words × Bool)) (lanes : (Std.Usize × Std.Usize))
  (texts : Slice text.Text) (sent : relay.Sent B Clause0_Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (relay.Sent B Clause0_Clause0_Word))
  := do
  let (formed, words, covered) := t
  if formed
  then
    if covered
    then
      let (r, texts1, p) ←
        relay.Relay.points base.Bit.Insts.Large_engineBaseBaseU64 texts
          sent.bits lanes 1#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (i, i1) := lanes
        let p1 ←
          relay.Relay.part base.Bit.Insts.Large_engineBaseHeldU64 self words
            1#usize i1
        let p2 ←
          base.Planes.add_at base.Bit.Insts.Large_engineBaseBaseU64 sent.e i p1
        ok (core.result.Result.Ok (), texts1, { sent with bits := p, e := p2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, texts1, { sent with bits := p })
    else
      let (r, texts1, p) ←
        relay.Relay.values base.Bit.Insts.Large_engineBaseBaseU64 texts 
          sent.e lanes 1#usize
      ok (r, texts1, { sent with e := p })
  else ok (core.result.Result.Ok (), texts, sent)

/-- [large_engine::relay::{large_engine::relay::Relay}::take_lift]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.take_lift
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (step : program.Step)
  (texts : Slice text.Text) (sent : relay.Sent B Clause0_Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (relay.Sent B Clause0_Clause0_Word))
  := do
  match step.kind with
  | program.Kind.Gate _ => ok (core.result.Result.Ok (), texts, sent)
  | program.Kind.Lift m _ formed words zero _ =>
    let i := alloc.vec.Vec.len sent.sizes
    let b := core.option.Option.is_some zero
    let (r, texts1, sent1) ←
      relay.Relay.take_form baseHeldInst self (formed, words, b) (i,
        step.count) texts sent
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, texts2, sent2) ←
        relay.Relay.take_square baseHeldInst self (m, zero) (i, step.count)
          texts1 sent1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 ← i + step.count
        let v ← alloc.vec.Vec.resize core.clone.CloneUsize sent2.sizes i1 m
        ok (core.result.Result.Ok (), texts2, { sent2 with sizes := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, texts2, sent2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, texts1, sent1)
  | program.Kind.Values _ _ => ok (core.result.Result.Ok (), texts, sent)

/-- [large_engine::relay::{large_engine::relay::Relay}::take_lifts]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.take_lifts_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (sent : relay.Sent B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text) ×
    (relay.Sent B Clause0_Clause0_Word)) ((core.result.Result Unit
    seed_engine.Abort) × (Slice text.Text) × (relay.Sent B
    Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), texts, sent))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps i1
    let (r, texts1, sent1) ←
      relay.Relay.take_lift baseHeldInst self s texts sent
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, texts1, sent1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, texts1, sent1))

/-- [large_engine::relay::{large_engine::relay::Relay}::take_lifts]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.take_lifts_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : relay.Relay) (v : alloc.vec.Vec Std.Usize) (texts : Slice text.Text)
  (sent : relay.Sent B Clause0_Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (relay.Sent B Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, texts1, sent1) => relay.Relay.take_lifts_loop.body
      baseHeldInst self v iter1 texts1 sent1)
    (iter, texts, sent)

/-- [large_engine::relay::{large_engine::relay::Relay}::take_lifts]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.take_lifts
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) («class» : places.Class)
  (texts : Slice text.Text) (sent : relay.Sent B Clause0_Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (relay.Sent B Clause0_Clause0_Word))
  := do
  let i := alloc.vec.Vec.len «class».steps
  relay.Relay.take_lifts_loop baseHeldInst { start := 0#usize, «end» := i }
    self «class».steps texts sent

/-- [large_engine::relay::{large_engine::relay::Relay}::lifts]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.lifts
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) («class» : places.Class)
  (texts : Slice text.Text) :
  Result ((core.result.Result (base.Planes B Clause0_Clause0_Word)
    seed_engine.Abort) × (Slice text.Text))
  := do
  let r ← baseHeldInst.BaseInst.RING
  let values ← points.Terms.values self.plan.terms r
  let i ← 8#usize * self.plan.terms.n
  let i1 ← lift (UScalar.cast_fromBool .Usize (¬ self.plan.values))
  let columns ← i * i1
  let bits ←
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 columns
      «class».lanes
  let squares ← base.Planes.new baseHeldInst.BaseInst columns «class».lanes
  let e ←
    base.Planes.new base.Bit.Insts.Large_engineBaseBaseU64 values «class».lanes
  let theta ← base.Planes.new baseHeldInst.BaseInst values «class».lanes
  let v := alloc.vec.Vec.with_capacity Std.Usize «class».lanes
  let (r1, texts1, sent) ←
    relay.Relay.take_lifts baseHeldInst self «class» texts
      { bits, squares, e, theta, sizes := v }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let sent1 ←
      if self.plan.values
      then ok sent
      else
        do
        let i2 ← lift (IScalar.hcast .Usize 0#isize)
        let m ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            base.Matrix) self.readers i2
        let p ←
          base.Matrix.apply base.Bit.Insts.Large_engineBaseBaseU64 m 
            sent.bits sent.e
        let r2 ← baseHeldInst.BaseInst.RING
        let i3 := read_discriminant r2
        let i4 ← lift (IScalar.hcast .Usize i3)
        let m1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            base.Matrix) self.readers i4
        let p1 ←
          base.Matrix.apply baseHeldInst.BaseInst m1 sent.squares sent.theta
        ok { sent with e := p, theta := p1 }
    let s := alloc.vec.Vec.deref sent1.sizes
    let p ← relay.roots baseHeldInst.BaseInst sent1.theta sent1.e s
    ok (core.result.Result.Ok p, texts1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (base.Planes B Clause0_Clause0_Word) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r2, texts1)

/-- [large_engine::relay::{large_engine::relay::Relay}::class]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.class
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) («class» : places.Class)
  (k : Std.Usize) (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      «class».steps 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps i
  match s.kind with
  | program.Kind.Gate _ =>
    if «class».kind = 1#usize
    then
      let (r, texts1) ← relay.Relay.lifts baseHeldInst self «class» texts
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (self1, replies1) ←
          relay.Relay.hand baseHeldInst self (program.Shape.Lanes, k) none val
            replies
        ok (core.result.Result.Ok (), self1, texts1, replies1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self, texts1, replies)
    else relay.Relay.gates baseHeldInst self «class» k texts replies
  | program.Kind.Lift _ _ _ _ _ _ =>
    if «class».kind = 1#usize
    then
      let (r, texts1) ← relay.Relay.lifts baseHeldInst self «class» texts
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (self1, replies1) ←
          relay.Relay.hand baseHeldInst self (program.Shape.Lanes, k) none val
            replies
        ok (core.result.Result.Ok (), self1, texts1, replies1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self, texts1, replies)
    else relay.Relay.gates baseHeldInst self «class» k texts replies
  | program.Kind.Values «to» words =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «class».steps 0#usize
    relay.Relay.by_values baseHeldInst self (i1, «to», words) k texts replies

/-- [large_engine::relay::{large_engine::relay::Relay}::class_any]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.class_any
  (self : relay.Relay) («class» : places.Class) (k : Std.Usize)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  match «class».ring with
  | base.Ring.Bit =>
    relay.Relay.class base.Bit.Insts.Large_engineBaseHeldU64 self «class» k
      texts replies
  | base.Ring.Small =>
    relay.Relay.class base.Small.Insts.Large_engineBaseHeldU32 self «class» k
      texts replies
  | base.Ring.Wide =>
    relay.Relay.class base.Wide.Insts.Large_engineBaseHeldU64 self «class» k
      texts replies
  | base.Ring.Q =>
    relay.Relay.class base.Q.Insts.Large_engineBaseHeldU32 self «class» k texts
      replies
  | base.Ring.Huge =>
    relay.Relay.class base.Wide.Insts.Large_engineBaseHeldU64 self «class» k
      texts replies

/-- [large_engine::relay::{large_engine::relay::Relay}::places]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.places_loop.body
  (classes : alloc.vec.Vec places.Class)
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Relay × (Slice
    text.Text) × (Slice text.Text)) ((core.result.Result Unit
    seed_engine.Abort) × relay.Relay × (Slice text.Text) × (Slice text.Text)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, texts, replies))
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice places.Class)
        classes k
    let (r, self1, texts1, replies1) ←
      relay.Relay.class_any self c k texts replies
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, texts1, replies1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, self1, texts1, replies1))

/-- [large_engine::relay::{large_engine::relay::Relay}::places]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.places_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (texts : Slice text.Text) (replies : Slice text.Text)
  (classes : alloc.vec.Vec places.Class) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  loop
    (fun (iter1, self1, texts1, replies1) => relay.Relay.places_loop.body
      classes iter1 self1 texts1 replies1)
    (iter, self, texts, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::places]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.places
  (self : relay.Relay) (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let classes ← places.classes self.plan self.round
  let i := alloc.vec.Vec.len classes
  relay.Relay.places_loop { start := 0#usize, «end» := i } self texts replies
    classes

/-- [large_engine::relay::{large_engine::relay::Relay}::hand_chosen]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.hand_chosen
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (i : Std.Usize)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let r ← baseHeldInst.BaseInst.RING
  let i1 ← base.Ring.planes r
  let i2 ← self.plan.terms.n * i1
  let x ← base.Planes.new baseHeldInst.BaseInst i2 n1.count
  let (r1, texts1, x1) ←
    relay.take_chosen baseHeldInst.BaseInst self.plan i texts x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (_, f, replies1) ←
      supply.hand baseHeldInst.BaseInst self.plan.terms self.fits
        (supply.Kind.Aimed n.shape, n1.count, i) (some x1, none) replies
    ok (core.result.Result.Ok (), { self with fits := f }, texts1, replies1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r2, self, texts1, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::chosen_any]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.chosen_any
  (self : relay.Relay) (i : Std.Usize) (texts : Slice text.Text)
  (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  match n.op with
  | program.Op.Drawn _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Given => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Chosen _ =>
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i
    match n1.ring with
    | base.Ring.Bit =>
      relay.Relay.hand_chosen base.Bit.Insts.Large_engineBaseHeldU64 self i
        texts replies
    | base.Ring.Small =>
      relay.Relay.hand_chosen base.Small.Insts.Large_engineBaseHeldU32 self i
        texts replies
    | base.Ring.Wide =>
      relay.Relay.hand_chosen base.Wide.Insts.Large_engineBaseHeldU64 self i
        texts replies
    | base.Ring.Q =>
      relay.Relay.hand_chosen base.Q.Insts.Large_engineBaseHeldU32 self i texts
        replies
    | base.Ring.Huge =>
      relay.Relay.hand_chosen base.Wide.Insts.Large_engineBaseHeldU64 self i
        texts replies
  | program.Op.Kept _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Root _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Iota _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Sum _ _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Parity _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Cast _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Part _ _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Join _ => ok (core.result.Result.Ok (), self, texts, replies)
  | program.Op.Pick _ _ => ok (core.result.Result.Ok (), self, texts, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::chosen]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.chosen_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Relay × (Slice
    text.Text) × (Slice text.Text)) ((core.result.Result Unit
    seed_engine.Abort) × relay.Relay × (Slice text.Text) × (Slice text.Text)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, texts, replies))
  | some i =>
    let (r, self1, texts1, replies1) ←
      relay.Relay.chosen_any self i texts replies
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, texts1, replies1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, self1, texts1, replies1))

/-- [large_engine::relay::{large_engine::relay::Relay}::chosen]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.chosen_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  loop
    (fun (iter1, self1, texts1, replies1) => relay.Relay.chosen_loop.body iter1
      self1 texts1 replies1)
    (iter, self, texts, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::chosen]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.chosen
  (self : relay.Relay) (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let i := alloc.vec.Vec.len self.plan.nodes
  relay.Relay.chosen_loop { start := 0#usize, «end» := i } self texts replies

/-- [large_engine::relay::{large_engine::relay::Relay}::hand_drawn]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.hand_drawn
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (p : (supply.Kind × Std.Usize))
  (p1 : ((Slice Std.Usize) × Std.Usize)) (held : Slice base.Data)
  (replies : Slice text.Text) :
  Result (relay.Relay × (Slice base.Data) × (Slice text.Text))
  := do
  let (_, lanes) := p1
  let (kind, pool) := p
  let d ← Slice.index_usize held 0#usize
  let r ← baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes r
  let i1 ← self.plan.terms.n * i
  let x ← run.gathered baseHeldInst self.plan p1 d i1
  let (shifts, f, replies1) ←
    supply.hand baseHeldInst.BaseInst self.plan.terms self.fits (kind, lanes,
      pool) (some x, none) replies
  let (_, i2) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Code ×
      Std.Usize)) self.plan.pools pool
  let held1 ← relay.settle baseHeldInst.BaseInst held shifts (lanes = i2)
  ok ({ self with fits := f }, held1, replies1)

/-- [large_engine::relay::{large_engine::relay::Relay}::hand_pool]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.hand_pool
  (self : relay.Relay) (pool : Std.Usize)
  (part : (base.Ring × (Option supply.Kind))) (held : Slice base.Data)
  (replies : Slice text.Text) :
  Result (relay.Relay × (Slice base.Data) × (Slice text.Text))
  := do
  let (nodes, lanes) ← places.drawn self.plan pool
  let (ring, o) := part
  match o with
  | none => ok (self, held, replies)
  | some kind =>
    if lanes > 0#usize
    then
      let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Huge
      if b
      then
        let s := alloc.vec.Vec.deref nodes
        relay.Relay.hand_drawn base.Huge.Insts.Large_engineBaseHeldU128 self
          (kind, pool) (s, lanes) held replies
      else
        match ring with
        | base.Ring.Bit =>
          let s := alloc.vec.Vec.deref nodes
          relay.Relay.hand_drawn base.Bit.Insts.Large_engineBaseHeldU64 self
            (kind, pool) (s, lanes) held replies
        | base.Ring.Small =>
          let s := alloc.vec.Vec.deref nodes
          relay.Relay.hand_drawn base.Small.Insts.Large_engineBaseHeldU32 self
            (kind, pool) (s, lanes) held replies
        | base.Ring.Wide =>
          let s := alloc.vec.Vec.deref nodes
          relay.Relay.hand_drawn base.Wide.Insts.Large_engineBaseHeldU64 self
            (kind, pool) (s, lanes) held replies
        | base.Ring.Q =>
          let s := alloc.vec.Vec.deref nodes
          relay.Relay.hand_drawn base.Q.Insts.Large_engineBaseHeldU32 self
            (kind, pool) (s, lanes) held replies
        | base.Ring.Huge =>
          let s := alloc.vec.Vec.deref nodes
          relay.Relay.hand_drawn base.Wide.Insts.Large_engineBaseHeldU64 self
            (kind, pool) (s, lanes) held replies
    else ok (self, held, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::merge]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.merge
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : relay.Relay) (kind : supply.Kind)
  (pool : (Std.Usize × Std.Usize)) (texts : Slice text.Text) :
  Result ((core.result.Result base.Data seed_engine.Abort) × (Slice text.Text))
  := do
  let merge ←
    supply.Merge.new baseHeldInst self.plan.terms kind pool self.plan.groups
  let (r, merge1, texts1) ←
    relay.take_lists baseHeldInst self.plan.terms merge texts
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let d ← supply.Merge.end baseHeldInst merge1 self.plan.terms self.without
    ok (core.result.Result.Ok d, texts1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        base.Data (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, texts1)

/-- [large_engine::relay::{large_engine::relay::Relay}::merge_any]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.merge_any
  (self : relay.Relay) (part : (base.Ring × (Option supply.Kind)))
  (pool : (Std.Usize × Std.Usize)) (texts : Slice text.Text) :
  Result ((core.result.Result base.Data seed_engine.Abort) × (Slice text.Text))
  := do
  let (ring, o) := part
  match o with
  | none => ok (core.result.Result.Ok base.Data.None, texts)
  | some kind =>
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Huge
    if b
    then
      relay.Relay.merge base.Huge.Insts.Large_engineBaseHeldU128 self kind pool
        texts
    else
      match ring with
      | base.Ring.Bit =>
        relay.Relay.merge base.Bit.Insts.Large_engineBaseHeldU64 self kind pool
          texts
      | base.Ring.Small =>
        relay.Relay.merge base.Small.Insts.Large_engineBaseHeldU32 self kind
          pool texts
      | base.Ring.Wide =>
        relay.Relay.merge base.Wide.Insts.Large_engineBaseHeldU64 self kind
          pool texts
      | base.Ring.Q =>
        relay.Relay.merge base.Q.Insts.Large_engineBaseHeldU32 self kind pool
          texts
      | base.Ring.Huge =>
        relay.Relay.merge base.Wide.Insts.Large_engineBaseHeldU64 self kind
          pool texts

/-- [large_engine::relay::{large_engine::relay::Relay}::merge_all]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.merge_all_loop.body
  (self : relay.Relay) (pool : (Std.Usize × Std.Usize))
  (parts : Slice (base.Ring × (Option supply.Kind)))
  (iter : core.ops.range.Range Std.Usize) (texts : Slice text.Text)
  (held : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice text.Text) ×
    (alloc.vec.Vec base.Data)) ((core.result.Result Unit seed_engine.Abort) ×
    (Slice text.Text) × (alloc.vec.Vec base.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), texts, held))
  | some k =>
    let p ← Slice.index_usize parts k
    let (r, texts1) ← relay.Relay.merge_any self p pool texts
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let held1 ← alloc.vec.Vec.push held val
      ok (cont (iter1, texts1, held1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, texts1, held))

/-- [large_engine::relay::{large_engine::relay::Relay}::merge_all]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.merge_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (pool : (Std.Usize × Std.Usize))
  (parts : Slice (base.Ring × (Option supply.Kind))) (texts : Slice text.Text)
  (held : alloc.vec.Vec base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (alloc.vec.Vec base.Data))
  := do
  loop
    (fun (iter1, texts1, held1) => relay.Relay.merge_all_loop.body self pool
      parts iter1 texts1 held1)
    (iter, texts, held)

/-- [large_engine::relay::{large_engine::relay::Relay}::merge_all]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.merge_all
  (self : relay.Relay) (pool : (Std.Usize × Std.Usize))
  (parts : Slice (base.Ring × (Option supply.Kind))) (texts : Slice text.Text)
  (held : alloc.vec.Vec base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice text.Text) ×
    (alloc.vec.Vec base.Data))
  := do
  let i := Slice.len parts
  relay.Relay.merge_all_loop { start := 0#usize, «end» := i } self pool parts
    texts held

/-- [large_engine::relay::{large_engine::relay::Relay}::pool]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.pool
  (self : relay.Relay) (pool : Std.Usize) (texts : Slice text.Text)
  (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let (code, count) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Code ×
      Std.Usize)) self.plan.pools pool
  let parts ← supply.parts code
  let s := alloc.vec.Vec.deref self.plan.pools
  let first ← supply.first self.plan.terms self.view s pool
  let s1 := alloc.vec.Vec.deref parts
  let (r, texts1, held) ←
    relay.Relay.merge_all self (count, first) s1 texts (alloc.vec.Vec.new
      base.Data)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
        (Option supply.Kind))) parts 0#usize
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut held)
    let (self1, s3, replies1) ← relay.Relay.hand_pool self pool p s2 replies
    let held1 := deref_mut_back s3
    let v ← alloc.vec.Vec.push self1.held held1
    ok (core.result.Result.Ok (), { self1 with held := v }, texts1, replies1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, texts1, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::pools]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.pools_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Relay × (Slice
    text.Text) × (Slice text.Text)) ((core.result.Result Unit
    seed_engine.Abort) × relay.Relay × (Slice text.Text) × (Slice text.Text)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, texts, replies))
  | some pool =>
    let (r, self1, texts1, replies1) ← relay.Relay.pool self pool texts replies
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, texts1, replies1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, self1, texts1, replies1))

/-- [large_engine::relay::{large_engine::relay::Relay}::pools]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.pools_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  loop
    (fun (iter1, self1, texts1, replies1) => relay.Relay.pools_loop.body iter1
      self1 texts1 replies1)
    (iter, self, texts, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::pools]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.pools
  (self : relay.Relay) (texts : Slice text.Text) (replies : Slice text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text))
  := do
  let i := alloc.vec.Vec.len self.plan.pools
  relay.Relay.pools_loop { start := 0#usize, «end» := i } self texts replies

/-- [large_engine::relay::{large_engine::relay::Relay}::read]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.read
  (self : relay.Relay) (stage : places.Stage) (texts : Slice text.Text)
  (replies : Slice text.Text) (shown : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × relay.Relay × (Slice
    text.Text) × (Slice text.Text) × text.Text)
  := do
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Deal
  if b
  then
    let (r, self1, texts1, replies1) ← relay.Relay.pools self texts replies
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, self2, texts2, replies2) ←
        relay.Relay.chosen self1 texts1 replies1
      ok (r1, self2, texts2, replies2, shown)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self1, texts1, replies1, shown)
  else
    let b1 ←
      places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Places
    if b1
    then
      let (r, self1, texts1, replies1) ← relay.Relay.places self texts replies
      ok (r, self1, texts1, replies1, shown)
    else
      let (r, texts1, shown1) ← relay.Relay.check self stage texts shown
      ok (r, self, texts1, replies, shown1)

/-- [large_engine::relay::{large_engine::relay::Relay}::heads]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.heads_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (head : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lists)
  | some j =>
    let v ← Slice.index_usize messages j
    let v1 ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v1
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize head i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := i1 }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let lists1 ← alloc.vec.Vec.push lists v2
    ok (cont (iter1, lists1))

/-- [large_engine::relay::{large_engine::relay::Relay}::heads]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.heads_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (head : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, lists1) => relay.Relay.heads_loop0.body messages head iter1
      lists1)
    (iter, lists)

/-- [large_engine::relay::{large_engine::relay::Relay}::heads]: loop body 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.heads_loop1.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (head : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lists)
  | some j =>
    let v ← Slice.index_usize messages j
    let v1 ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v1
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize head i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := i1 }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let lists1 ← alloc.vec.Vec.push lists v2
    ok (cont (iter1, lists1))

/-- [large_engine::relay::{large_engine::relay::Relay}::heads]: loop 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.heads_loop1
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (head : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, lists1) => relay.Relay.heads_loop1.body messages head iter1
      lists1)
    (iter, lists)

/-- [large_engine::relay::{large_engine::relay::Relay}::heads]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.heads
  (self : relay.Relay) (stage : places.Stage)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Std.Usize) seed_engine.Abort)
  := do
  if self.round <= 2#usize
  then
    let r ← macs.sums messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self.plan.terms.n - 1#usize
      let i1 ← 32#usize * i
      ok (core.result.Result.Ok (val, i1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
        (core.convert.FromSame seed_engine.Abort) residual
  else
    let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Echo
    if b
    then
      let r ← macs.sums messages
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← self.plan.terms.n - 1#usize
        let i1 ← 32#usize * i
        ok (core.result.Result.Ok (val, i1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
          (core.convert.FromSame seed_engine.Abort) residual
    else
      let b1 ←
        places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Form
      if b1
      then
        let parts ← places.listed self.plan stage
        let lists :=
          alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) self.plan.terms.n
        let s := alloc.vec.Vec.deref parts
        let (head, _) ← list.bytes self.plan.terms s
        let lists1 ←
          relay.Relay.heads_loop0
            { start := 0#usize, «end» := self.plan.terms.n } messages lists
            head
        let s1 := alloc.vec.Vec.deref parts
        let s2 := alloc.vec.Vec.deref lists1
        let r ← list.relay self.plan.terms s1 s2
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (v, _) := val
          ok (core.result.Result.Ok (v, head))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
            (core.convert.FromSame seed_engine.Abort) residual
      else
        let b2 ←
          places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Last
        if b2
        then
          let parts ← places.listed self.plan stage
          let lists :=
            alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8)
              self.plan.terms.n
          let s := alloc.vec.Vec.deref parts
          let (head, _) ← list.bytes self.plan.terms s
          let lists1 ←
            relay.Relay.heads_loop1
              { start := 0#usize, «end» := self.plan.terms.n } messages lists
              head
          let s1 := alloc.vec.Vec.deref parts
          let s2 := alloc.vec.Vec.deref lists1
          let r ← list.relay self.plan.terms s1 s2
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (v, _) := val
            ok (core.result.Result.Ok (v, head))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
              (core.convert.FromSame seed_engine.Abort) residual
        else
          let v ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) self.plan.terms.n
          let b3 ←
            places.Stage.Insts.CoreCmpPartialEqStage.eq stage
              places.Stage.Notes
          let i ← lift (UScalar.cast_fromBool .Usize b3)
          let i1 ← 32#usize * i
          ok (core.result.Result.Ok (v, i1))

/-- [large_engine::relay::{large_engine::relay::Relay}::answer]: loop body 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.answer_loop0.body
  (iter : core.ops.range.Range Std.Usize) (replies : alloc.vec.Vec text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    text.Text)) (alloc.vec.Vec text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some _ =>
    let t ← text.Text.Insts.CoreDefaultDefault.default
    let replies1 ← alloc.vec.Vec.push replies t
    ok (cont (iter1, replies1))

/-- [large_engine::relay::{large_engine::relay::Relay}::answer]: loop 0:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.answer_loop0
  (iter : core.ops.range.Range Std.Usize) (replies : alloc.vec.Vec text.Text) :
  Result (alloc.vec.Vec text.Text)
  := do
  loop
    (fun (iter1, replies1) => relay.Relay.answer_loop0.body iter1 replies1)
    (iter, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::answer]: loop body 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.answer_loop1.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (tail : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tail)
  | some j =>
    let v ← Slice.index_usize messages j
    let s := alloc.vec.Vec.deref v
    let tail1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tail s
    ok (cont (iter1, tail1))

/-- [large_engine::relay::{large_engine::relay::Relay}::answer]: loop 1:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.answer_loop1
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (tail : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, tail1) => relay.Relay.answer_loop1.body messages iter1 tail1)
    (iter, tail)

/-- [large_engine::relay::{large_engine::relay::Relay}::answer]: loop body 2:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.large_engine.relay.Relay.answer_loop2.body
  (tail : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec text.Text)) (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice text.Text)
        replies j
    let (t1, t2) ← core.mem.take text.Text.Insts.CoreDefaultDefault t
    let (v, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out j
    let v1 ← text.Text.end t1 v
    let out1 := index_mut_back1 v1
    let (v2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out1 j
    let s := alloc.vec.Vec.deref tail
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
    let out2 := index_mut_back2 v3
    let replies1 := index_mut_back t2
    ok (cont (iter1, out2, replies1))

/-- [large_engine::relay::{large_engine::relay::Relay}::answer]: loop 2:
    Source: 'large-engine/src/relay.rs' -/
@[rust_loop]
def _root_.large_engine.relay.Relay.answer_loop2
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec text.Text) (tail : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, replies1) => relay.Relay.answer_loop2.body tail iter1
      out1 replies1)
    (iter, out, replies)

/-- [large_engine::relay::{large_engine::relay::Relay}::answer]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.answer
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × relay.Relay)
  := do
  let stage ← places.stage self.plan self.round
  let r ← relay.Relay.heads self stage messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (out, head) := val
    let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Form
    let «public» ←
      if b
      then
        do
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) out 0#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) out 0#usize
        let i := alloc.vec.Vec.len v1
        let i1 ← i - 32#usize
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) v { «end» := i1 }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
          Std.U8) s
      else
        do
        let b1 ←
          places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Last
        if b1
        then
          let v ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) out 0#usize
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) out 0#usize
          let i := alloc.vec.Vec.len v1
          let i1 ← i - 32#usize
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              Std.U8) v { «end» := i1 }
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
            Std.U8) s
        else ok (alloc.vec.Vec.new Std.U8)
    let r1 ← relay.tails messages head
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let replies := alloc.vec.Vec.with_capacity text.Text self.plan.terms.n
      let shown ← text.Text.Insts.CoreDefaultDefault.default
      let replies1 ←
        relay.Relay.answer_loop0
          { start := 0#usize, «end» := self.plan.terms.n } replies
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val1)
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut replies1)
      let (r2, self1, s2, s3, shown1) ← relay.Relay.read self stage s s1 shown
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let tail ← text.Text.end shown1 (alloc.vec.Vec.new Std.U8)
        let texts := deref_mut_back s2
        let s4 := alloc.vec.Vec.deref texts
        let r3 ← relay.all_done s4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b1 ←
            places.Stage.Insts.CoreCmpPartialEqStage.eq stage
              places.Stage.Notes
          let (replies2, i) ←
            if b1
            then
              let replies3 := deref_mut_back1 s3
              ok (replies3, self.plan.terms.n)
            else let replies3 := deref_mut_back1 s3
                 ok (replies3, 0#usize)
          let tail1 ←
            relay.Relay.answer_loop1 { start := 0#usize, «end» := i } messages
              tail
          let out1 ←
            relay.Relay.answer_loop2
              { start := 0#usize, «end» := self.plan.terms.n } out replies2
              tail1
          let b2 ←
            core.cmp.PartialEq.ne.trait_default
              places.Stage.Insts.CoreCmpPartialEqStage stage places.Stage.Notes
          let (self2, public1) ←
            if b2
            then
              do
              let s5 := alloc.vec.Vec.deref tail1
              let public2 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «public» s5
              ok (self1, public2)
            else
              do
              let i1 ← rule.NOTES
              let b3 ← rule.off self1.without i1
              let v ←
                if b3
                then ok «public»
                else
                  let s5 := alloc.vec.Vec.deref tail1
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «public»
                    s5
              ok (self1, v)
          let b3 ←
            core.cmp.PartialEq.ne.trait_default
              places.Stage.Insts.CoreCmpPartialEqStage stage places.Stage.Last
          if b3
          then
            let s5 := alloc.vec.Vec.deref public1
            let a ← macs.chain self.round self2.view s5
            ok (core.result.Result.Ok out1, { self2 with view := a })
          else ok (core.result.Result.Ok out1, self2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, self)

/-- [large_engine::relay::{large_engine::relay::Relay}::round]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.impl.round
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × relay.Relay)
  := do
  if self.stopped
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let b ← relay.Relay.ended self
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let i := Slice.len messages
      if i != self.plan.terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let i1 ← self.round + 1#usize
        let (out, self1) ←
          relay.Relay.answer { self with round := i1 } messages
        let b1 ← core.result.Result.is_err out
        if b1
        then
          let v ← alloc.vec.Vec.clear Global self1.held
          ok (out, { self1 with held := v, stopped := true })
        else
          let b2 ← relay.Relay.ended { self1 with stopped := false }
          if b2
          then
            let v ← alloc.vec.Vec.clear Global self1.held
            ok (out, { self1 with held := v, stopped := false })
          else ok (out, { self1 with stopped := false })

/-- [large_engine::relay::{large_engine::relay::Relay}::digest]:
    Source: 'large-engine/src/relay.rs' -/
def _root_.large_engine.relay.Relay.digest
  (self : relay.Relay) : Result (Array Std.U8 64#usize) := do
  ok self.view

end large_engine
