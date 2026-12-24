-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.CoreSrcSliceCmp
import Rust.MoulinMajority.Funs.Decode
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Keygen
import Rust.MoulinMajority.Funs.Lib
import Rust.MoulinMajority.Funs.PackedDesk
import Rust.MoulinMajority.Funs.Prepare
import Rust.MoulinMajority.Funs.PrepareEither
import Rust.MoulinMajority.Funs.Reshare
import Rust.MoulinMajority.Funs.Rounding
import Rust.MoulinMajority.Funs.Select
import Rust.MoulinMajority.Funs.Sign
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::coordinator::blames]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.blames
  (set : Slice Std.U8) (own : Std.U8) (message : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len message
  if i = 1#usize
  then
    let i1 ← Slice.index_usize message 0#usize
    if i1 != own
    then let i2 ← Slice.index_usize message 0#usize
         decode.lists set i2
    else ok false
  else ok false

/-- [moulin_majority::coordinator::complaint]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.complaint
  (set : Slice Std.U8) (own : Std.U8) (message : Slice Std.U8)
  (found : select.Findings) :
  Result (Bool × select.Findings)
  := do
  let blames ← coordinator.blames set own message
  if blames
  then
    let i ← Slice.index_usize message 0#usize
    let v ← alloc.vec.Vec.push found.disputes (own, i)
    ok (true, { found with disputes := v })
  else ok (false, found)

/-- [moulin_majority::coordinator::heard]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.heard
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (j : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  let i := Slice.len messages
  if j >= i
  then ok (alloc.vec.Vec.new Std.U8, false)
  else
    let o ← Slice.index_usize messages j
    match o with
    | none => ok (alloc.vec.Vec.new Std.U8, false)
    | some message =>
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 message
      ok (v, true)

/-- [moulin_majority::coordinator::complaints]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.complaints_loop.body
  (group1 : group.Group) (set : Slice Std.U8)
  (messages : Slice (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (found : select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Findings)
    select.Findings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let i ← group.Group.point group1 j
    let (v, _) ← coordinator.heard messages j
    let s := alloc.vec.Vec.deref v
    let (_, found1) ← coordinator.complaint set i s found
    ok (cont (iter1, found1))

/-- [moulin_majority::coordinator::complaints]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.complaints_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (set : Slice Std.U8) (messages : Slice (Option (alloc.vec.Vec Std.U8)))
  (found : select.Findings) :
  Result select.Findings
  := do
  loop
    (fun (iter1, found1) => coordinator.complaints_loop.body group1 set
      messages iter1 found1)
    (iter, found)

/-- [moulin_majority::coordinator::complaints]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.complaints
  (group1 : group.Group) (set : Slice Std.U8)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result select.Findings
  := do
  let found ← select.Findings.Insts.CoreDefaultDefault.default
  let i ← group.Group.size group1
  coordinator.complaints_loop { start := 0#usize, «end» := i } group1 set
    messages found

/-- [moulin_majority::coordinator::take]: loop body 1:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.take_loop0_loop0.body
  (fields : Slice wire.Field) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sends : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sends)
  | some n =>
    if sends
    then ok (cont (iter1, true))
    else
      let f ← Slice.index_usize fields n
      let s := alloc.vec.Vec.deref f.from
      let sends1 ← group.has s j
      ok (cont (iter1, sends1))

/-- [moulin_majority::coordinator::take]: loop 1:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.take_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (j : Std.Usize) (sends : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sends1) => coordinator.take_loop0_loop0.body fields j iter1
      sends1)
    (iter, sends)

/-- [moulin_majority::coordinator::take]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.take_loop0.body
  (fields : Slice wire.Field) (group1 : group.Group) (set : Slice Std.U8)
  (messages : Slice (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (found : select.Findings)
  (cuts : alloc.vec.Vec wire.Cut) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Findings ×
    (alloc.vec.Vec wire.Cut)) (select.Findings × (alloc.vec.Vec wire.Cut)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, cuts))
  | some j =>
    let p ← coordinator.heard messages j
    let b ← core.slice.Slice.is_empty set
    let (message, came) := p
    let i := Slice.len fields
    let sends ←
      coordinator.take_loop0_loop0 { start := 0#usize, «end» := i } fields j (¬
        b)
    if sends
    then
      if came
      then
        let i1 ← group.Group.point group1 j
        let s := alloc.vec.Vec.deref message
        let (b1, found1) ← coordinator.complaint set i1 s found
        if b1
        then ok (cont (iter1, found1, cuts))
        else
          let s1 := alloc.vec.Vec.deref message
          let o1 ← wire.Cut.message fields j s1
          match o1 with
          | none =>
            let i2 ← group.Group.point group1 j
            let v ← alloc.vec.Vec.push found1.cheaters i2
            ok (cont (iter1, { found1 with cheaters := v }, cuts))
          | some cut =>
            let cuts1 ← alloc.vec.Vec.push cuts cut
            ok (cont (iter1, found1, cuts1))
      else
        let i1 ← group.Group.point group1 j
        let v ← alloc.vec.Vec.push found.silent i1
        ok (cont (iter1, { found with silent := v }, cuts))
    else
      let i1 ← group.Group.point group1 j
      let s := alloc.vec.Vec.deref message
      let (b1, found1) ← coordinator.complaint set i1 s found
      if b1
      then ok (cont (iter1, found1, cuts))
      else
        let s1 := alloc.vec.Vec.deref message
        let o1 ← wire.Cut.message fields j s1
        match o1 with
        | none =>
          let i2 ← group.Group.point group1 j
          let v ← alloc.vec.Vec.push found1.cheaters i2
          ok (cont (iter1, { found1 with cheaters := v }, cuts))
        | some cut =>
          let cuts1 ← alloc.vec.Vec.push cuts cut
          ok (cont (iter1, found1, cuts1))

/-- [moulin_majority::coordinator::take]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.take_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : Slice wire.Field)
  (group1 : group.Group) (set : Slice Std.U8)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (found : select.Findings)
  (cuts : alloc.vec.Vec wire.Cut) :
  Result (select.Findings × (alloc.vec.Vec wire.Cut))
  := do
  loop
    (fun (iter1, found1, cuts1) => coordinator.take_loop0.body fields group1
      set messages iter1 found1 cuts1)
    (iter, found, cuts)

/-- [moulin_majority::coordinator::take]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.take
  (fields : Slice wire.Field) (group1 : group.Group) (set : Slice Std.U8)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result (alloc.vec.Vec wire.Cut) coordinator.Failure)
  := do
  let found ← select.Findings.Insts.CoreDefaultDefault.default
  let i ← group.Group.size group1
  let (found1, cuts) ←
    coordinator.take_loop0 { start := 0#usize, «end» := i } fields group1 set
      messages found (alloc.vec.Vec.new wire.Cut)
  let i1 := alloc.vec.Vec.len cuts
  let i2 ← group.Group.size group1
  if i1 = i2
  then ok (core.result.Result.Ok cuts)
  else ok (core.result.Result.Err (coordinator.Failure.Found found1))

/-- [moulin_majority::coordinator::rows]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.rows_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (cuts : Slice wire.Cut) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let c ← Slice.index_usize cuts j
    let s ← wire.Cut.at c 0#usize
    let rows1 ← moulin_core.pack.read_into moulin_corefieldScalarInst s rows
    ok (cont (iter1, rows1))

/-- [moulin_majority::coordinator::rows]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.rows_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (cuts : Slice wire.Cut)
  (rows : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => coordinator.rows_loop.body
      moulin_corefieldScalarInst cuts iter1 rows1)
    (iter, rows)

/-- [moulin_majority::coordinator::rows]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.rows
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (cuts : Slice wire.Cut) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len cuts
  coordinator.rows_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } cuts (alloc.vec.Vec.new F)

/-- [moulin_majority::coordinator::column]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.column_loop.body
  {F : Type} (rows : Slice F) (parties : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some j =>
    let i := Slice.len rows
    let i1 ← i / parties
    let i2 ← i1 * j
    let i3 ← i2 + k
    let t ← Slice.index_usize rows i3
    let column1 ← alloc.vec.Vec.push column t
    ok (cont (iter1, column1))

/-- [moulin_majority::coordinator::column]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.column_loop
  {F : Type} (iter : core.ops.range.Range Std.Usize) (rows : Slice F)
  (parties : Std.Usize) (k : Std.Usize) (column : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, column1) => coordinator.column_loop.body rows parties k iter1
      column1)
    (iter, column)

/-- [moulin_majority::coordinator::column]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.column
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rows : Slice F) (parties : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let column := alloc.vec.Vec.with_capacity F parties
  coordinator.column_loop { start := 0#usize, «end» := parties } rows parties k
    column

/-- [moulin_majority::coordinator::consistent]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.consistent_loop0.body
  (k : group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (fit : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.U8) (cuts : Slice wire.Cut)
  (due : alloc.vec.Vec Std.U8) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Findings)
    select.Findings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let c ← Slice.index_usize cuts j
    let s ← wire.Cut.at c 0#usize
    let i3 ← row * j
    let i4 ← j + 1#usize
    let i5 ← row * i4
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        due { start := i3, «end» := i5 }
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then
      let i6 ←
        group.Group.point
          {
            kind := k,
            old := v,
            new := i,
            f := fit,
            new_f := i1,
            k := i2,
            holders := v1,
            joining := v2
          } j
      let v3 ← alloc.vec.Vec.push found.cheaters i6
      ok (cont (iter1, { found with cheaters := v3 }))
    else ok (cont (iter1, found))

/-- [moulin_majority::coordinator::consistent]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.consistent_loop0
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (fit : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (cuts : Slice wire.Cut) (due : alloc.vec.Vec Std.U8)
  (found : select.Findings) (row : Std.Usize) :
  Result select.Findings
  := do
  loop
    (fun (iter1, found1) => coordinator.consistent_loop0.body k v i fit i1 i2
      v1 v2 cuts due row iter1 found1)
    (iter, found)

/-- [moulin_majority::coordinator::consistent]: loop body 1:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.consistent_loop1.body
  (cuts : Slice wire.Cut) (rows : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (misfit : alloc.vec.Vec decode.Column) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    decode.Column)) (alloc.vec.Vec decode.Column))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done misfit)
  | some k =>
    let s := alloc.vec.Vec.deref rows
    let i := Slice.len cuts
    let v ←
      coordinator.column moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s i
        k
    let misfit1 ← alloc.vec.Vec.push misfit (decode.Column.Q v)
    ok (cont (iter1, misfit1))

/-- [moulin_majority::coordinator::consistent]: loop 1:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.consistent_loop1
  (iter : core.ops.range.Range Std.Usize) (cuts : Slice wire.Cut)
  (misfit : alloc.vec.Vec decode.Column)
  (rows : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec decode.Column)
  := do
  loop
    (fun (iter1, misfit1) => coordinator.consistent_loop1.body cuts rows iter1
      misfit1)
    (iter, misfit)

/-- [moulin_majority::coordinator::consistent]: loop body 2:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.consistent_loop2.body
  (cuts : Slice wire.Cut) (rows : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (misfit : alloc.vec.Vec decode.Column) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    decode.Column)) (alloc.vec.Vec decode.Column))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done misfit)
  | some k =>
    let s := alloc.vec.Vec.deref rows
    let i := Slice.len cuts
    let v ←
      coordinator.column moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s i
        k
    let misfit1 ← alloc.vec.Vec.push misfit (decode.Column.P v)
    ok (cont (iter1, misfit1))

/-- [moulin_majority::coordinator::consistent]: loop 2:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.consistent_loop2
  (iter : core.ops.range.Range Std.Usize) (cuts : Slice wire.Cut)
  (misfit : alloc.vec.Vec decode.Column)
  (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec decode.Column)
  := do
  loop
    (fun (iter1, misfit1) => coordinator.consistent_loop2.body cuts rows iter1
      misfit1)
    (iter, misfit)

/-- [moulin_majority::coordinator::consistent]: loop body 3:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.consistent_loop3.body
  (cuts : Slice wire.Cut) (rows : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (misfit : alloc.vec.Vec decode.Column) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    decode.Column)) (alloc.vec.Vec decode.Column))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done misfit)
  | some k =>
    let s := alloc.vec.Vec.deref rows
    let i := Slice.len cuts
    let v ←
      coordinator.column moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s i
        k
    let misfit1 ← alloc.vec.Vec.push misfit (decode.Column.Q v)
    ok (cont (iter1, misfit1))

/-- [moulin_majority::coordinator::consistent]: loop 3:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.consistent_loop3
  (iter : core.ops.range.Range Std.Usize) (cuts : Slice wire.Cut)
  (misfit : alloc.vec.Vec decode.Column)
  (rows : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec decode.Column)
  := do
  loop
    (fun (iter1, misfit1) => coordinator.consistent_loop3.body cuts rows iter1
      misfit1)
    (iter, misfit)

/-- [moulin_majority::coordinator::consistent]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.consistent
  (field : wire.Field) (group1 : group.Group) (cuts : Slice wire.Cut)
  (due : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) coordinator.Failure) ×
    (alloc.vec.Vec Std.U8))
  := do
  let found ← select.Findings.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len due
  let i1 := Slice.len cuts
  let row ← i / i1
  let b ← alloc.vec.Vec.is_empty Global due
  let i2 ← if b
           then ok 0#usize
           else ok (Slice.len cuts)
  let found1 ←
    coordinator.consistent_loop0 { start := 0#usize, «end» := i2 } group1.kind
      group1.old group1.new group1.f group1.new_f group1.k group1.holders
      group1.joining cuts due found row
  let b1 ← alloc.vec.Vec.is_empty Global found1.cheaters
  if b1
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) field.entry 0#usize
    let b2 ← alloc.vec.Vec.is_empty Global v
    if b2
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec moulin_core.pack.Vector)) field.entry 0#usize
      let b3 ← alloc.vec.Vec.is_empty Global v1
      if b3
      then
        let b4 ←
          alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new decode.Column)
        if b4
        then
          let b5 ←
            wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
              wire.Route.Spread
          if b5
          then
            let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
            let s1 ← wire.Field.spread field group1 s
            let v2 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) s1
            let s2 := alloc.vec.Vec.deref v2
            let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
          else
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
              alloc.vec.Vec.new Std.U8)
        else
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
          ok (core.result.Result.Err (coordinator.Failure.Found
            {
              found1
                with
                misfit :=
                  (some
                    {
                      parties := v2,
                      degree := group1.f,
                      values := (alloc.vec.Vec.new decode.Column)
                    })
            }), due)
      else
        let rows ←
          coordinator.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
            cuts
        let s := alloc.vec.Vec.deref group1.old
        let f ←
          moulin_core.shamir.Fit.at_zero
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s group1.f
        let s1 := alloc.vec.Vec.deref rows
        let o ←
          moulin_core.shamir.Fit.open
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar f s1
        match o with
        | none =>
          let i3 := alloc.vec.Vec.len rows
          let i4 := Slice.len cuts
          let i5 ← i3 / i4
          let misfit ←
            coordinator.consistent_loop1 { start := 0#usize, «end» := i5 } cuts
              (alloc.vec.Vec.new decode.Column) rows
          let b4 ← alloc.vec.Vec.is_empty Global misfit
          if b4
          then
            let b5 ←
              wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
                wire.Route.Spread
            if b5
            then
              let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
              let s3 ← wire.Field.spread field group1 s2
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s3
              let s4 := alloc.vec.Vec.deref v2
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
            else
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                alloc.vec.Vec.new Std.U8)
          else
            let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
            ok (core.result.Result.Err (coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      { parties := v2, degree := group1.f, values := misfit })
              }), due)
        | some opened =>
          let s2 := alloc.vec.Vec.deref opened
          let values ←
            moulin_core.pack.write_values
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
          let b4 ←
            alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new decode.Column)
          if b4
          then
            let b5 ←
              wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
                wire.Route.Spread
            if b5
            then
              let s3 := alloc.vec.Vec.deref values
              let s4 ← wire.Field.spread field group1 s3
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s4
              let s5 := alloc.vec.Vec.deref v2
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
              ok (core.result.Result.Ok values, due1)
            else ok (core.result.Result.Ok values, alloc.vec.Vec.new Std.U8)
          else
            let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
            ok (core.result.Result.Err (coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      {
                        parties := v2,
                        degree := group1.f,
                        values := (alloc.vec.Vec.new decode.Column)
                      })
              }), due)
    else
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec moulin_core.pack.Vector)) field.entry 0#usize
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.pack.Vector) v1 0#usize
      let i3 ← moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
      if v2.modulus = i3
      then
        let rows ←
          coordinator.rows moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
            cuts
        let s := alloc.vec.Vec.deref group1.old
        let f ←
          moulin_core.shamir.Fit.at_zero
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s group1.f
        let s1 := alloc.vec.Vec.deref rows
        let o ←
          moulin_core.shamir.Fit.open
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f s1
        match o with
        | none =>
          let i4 := alloc.vec.Vec.len rows
          let i5 := Slice.len cuts
          let i6 ← i4 / i5
          let misfit ←
            coordinator.consistent_loop2 { start := 0#usize, «end» := i6 } cuts
              (alloc.vec.Vec.new decode.Column) rows
          let b3 ← alloc.vec.Vec.is_empty Global misfit
          if b3
          then
            let b4 ←
              wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
                wire.Route.Spread
            if b4
            then
              let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
              let s3 ← wire.Field.spread field group1 s2
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s3
              let s4 := alloc.vec.Vec.deref v3
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
            else
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                alloc.vec.Vec.new Std.U8)
          else
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
            ok (core.result.Result.Err (coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      { parties := v3, degree := group1.f, values := misfit })
              }), due)
        | some opened =>
          let s2 := alloc.vec.Vec.deref opened
          let values ←
            moulin_core.pack.write_values
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
          let b3 ←
            alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new decode.Column)
          if b3
          then
            let b4 ←
              wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
                wire.Route.Spread
            if b4
            then
              let s3 := alloc.vec.Vec.deref values
              let s4 ← wire.Field.spread field group1 s3
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s4
              let s5 := alloc.vec.Vec.deref v3
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
              ok (core.result.Result.Ok values, due1)
            else ok (core.result.Result.Ok values, alloc.vec.Vec.new Std.U8)
          else
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
            ok (core.result.Result.Err (coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      {
                        parties := v3,
                        degree := group1.f,
                        values := (alloc.vec.Vec.new decode.Column)
                      })
              }), due)
      else
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec moulin_core.pack.Vector)) field.entry 0#usize
        let b3 ← alloc.vec.Vec.is_empty Global v3
        if b3
        then
          let b4 ←
            alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new decode.Column)
          if b4
          then
            let b5 ←
              wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
                wire.Route.Spread
            if b5
            then
              let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
              let s1 ← wire.Field.spread field group1 s
              let v4 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s1
              let s2 := alloc.vec.Vec.deref v4
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
            else
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                alloc.vec.Vec.new Std.U8)
          else
            let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
            ok (core.result.Result.Err (coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      {
                        parties := v4,
                        degree := group1.f,
                        values := (alloc.vec.Vec.new decode.Column)
                      })
              }), due)
        else
          let rows ←
            coordinator.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
              cuts
          let s := alloc.vec.Vec.deref group1.old
          let f ←
            moulin_core.shamir.Fit.at_zero
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s group1.f
          let s1 := alloc.vec.Vec.deref rows
          let o ←
            moulin_core.shamir.Fit.open
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar f s1
          match o with
          | none =>
            let i4 := alloc.vec.Vec.len rows
            let i5 := Slice.len cuts
            let i6 ← i4 / i5
            let misfit ←
              coordinator.consistent_loop3 { start := 0#usize, «end» := i6 }
                cuts (alloc.vec.Vec.new decode.Column) rows
            let b4 ← alloc.vec.Vec.is_empty Global misfit
            if b4
            then
              let b5 ←
                wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
                  wire.Route.Spread
              if b5
              then
                let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
                let s3 ← wire.Field.spread field group1 s2
                let v4 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    U8.Insts.ZeroizeDefaultIsZeroes) s3
                let s4 := alloc.vec.Vec.deref v4
                let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
                ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
              else
                ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                  alloc.vec.Vec.new Std.U8)
            else
              let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
              ok (core.result.Result.Err (coordinator.Failure.Found
                {
                  found1
                    with
                    misfit :=
                      (some
                        { parties := v4, degree := group1.f, values := misfit })
                }), due)
          | some opened =>
            let s2 := alloc.vec.Vec.deref opened
            let values ←
              moulin_core.pack.write_values
                moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
            let b4 ←
              alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new decode.Column)
            if b4
            then
              let b5 ←
                wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route
                  wire.Route.Spread
              if b5
              then
                let s3 := alloc.vec.Vec.deref values
                let s4 ← wire.Field.spread field group1 s3
                let v4 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    U8.Insts.ZeroizeDefaultIsZeroes) s4
                let s5 := alloc.vec.Vec.deref v4
                let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
                ok (core.result.Result.Ok values, due1)
              else ok (core.result.Result.Ok values, alloc.vec.Vec.new Std.U8)
            else
              let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group1.old
              ok (core.result.Result.Err (coordinator.Failure.Found
                {
                  found1
                    with
                    misfit :=
                      (some
                        {
                          parties := v4,
                          degree := group1.f,
                          values := (alloc.vec.Vec.new decode.Column)
                        })
                }), due)
  else ok (core.result.Result.Err (coordinator.Failure.Found found1), due)

/-- [moulin_majority::coordinator::spread_fits]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.spread_fits
  (field : wire.Field) (group1 : group.Group) (cuts : Slice wire.Cut) :
  Result Bool
  := do
  let b ←
    wire.Route.Insts.CoreCmpPartialEqRoute.eq field.route wire.Route.Spread
  if b
  then
    let (r, _) ←
      coordinator.consistent field group1 cuts (alloc.vec.Vec.new Std.U8)
    core.result.Result.is_ok r
  else ok true

/-- [moulin_majority::coordinator::digest]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.digest_loop.body
  (cut : wire.Cut) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some n =>
    let i ← 2#usize * n
    let s ← wire.Cut.at cut i
    let entries1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entries s
    ok (cont (iter1, entries1))

/-- [moulin_majority::coordinator::digest]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.digest_loop
  (iter : core.ops.range.Range Std.Usize) (cut : wire.Cut)
  (entries : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, entries1) => coordinator.digest_loop.body cut iter1 entries1)
    (iter, entries)

/-- [moulin_majority::coordinator::digest]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.digest
  (cut : wire.Cut) (fields : Std.Usize) : Result (Array Std.U8 64#usize) := do
  let entries ←
    coordinator.digest_loop { start := 0#usize, «end» := fields } cut
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref entries
  moulin_core.hash.hash_long suite.MESSAGE s

/-- [moulin_majority::coordinator::{impl core::ops::drop::Drop for moulin_majority::coordinator::Preparing<P>}::drop]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.Insts.CoreOpsDropDrop.drop
  {P : Type} (self : coordinator.Preparing P) :
  Result (coordinator.Preparing P)
  := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.strings
  ok { self with strings := a }

/-- Trait implementation: [moulin_majority::coordinator::{impl core::ops::drop::Drop for moulin_majority::coordinator::Preparing<P>}]
    Source: 'moulin/majority/src/coordinator.rs' -/
@[reducible]
def _root_.moulin_majority.coordinator.Preparing.Insts.CoreOpsDropDrop (P : Type) : core.ops.drop.Drop
  (coordinator.Preparing P) := {
  drop := coordinator.Preparing.Insts.CoreOpsDropDrop.drop
}

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::start_on]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.start_on
  {P : Type} (prepareProgramInst : prepare.Program P) (on : committee.Shared)
  (task : committee.Task) (strings : Array (Array Std.U8 64#usize) 2#usize) :
  Result ((coordinator.Preparing P) × (alloc.vec.Vec Std.U8))
  := do
  let follower ← prepare.Prepare.follow prepareProgramInst task on.key
  let bytes ← committee.Task.write task
  let desk ← packed.desk.Desk.new task
  let s ← committee.Shared.Insts.CoreCloneClone.clone on
  ok
    ({
       task,
       on := s,
       follower,
       strings,
       nonces := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       seeds := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       commitments := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       digests := (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U8 64#usize))),
       replies := (alloc.vec.Vec.new wire.Reply),
       rounded := (alloc.vec.Vec.new moulin_core.field.Fq),
       desk,
       due := (alloc.vec.Vec.new Std.U8),
       ended := false
     }, bytes)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<moulin_majority::prepare::Either>}::start]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.PreparingEither.start
  (on : committee.Shared) (set : Slice Std.U8) (a : Array Std.Usize 3#usize)
  (strings : Array (Array Std.U8 64#usize) 2#usize) :
  Result (Option ((coordinator.Preparing prepare.Either) × (alloc.vec.Vec
    Std.U8)))
  := do
  let attempts ← Array.index_usize a 0#usize
  let k ← Array.index_usize a 1#usize
  let w ← Array.index_usize a 2#usize
  let o ← committee.Task.batch on set attempts k w
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ←
      coordinator.Preparing.start_on
        prepare.Either.Insts.Moulin_majorityPrepareProgram on val strings
    ok (some p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((coordinator.Preparing prepare.Either) × (alloc.vec.Vec Std.U8))
      residual

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::channel]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.channel
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) :
  Result channel.Channel
  := do
  let e ← prepare.Prepare.impl.early prepareProgramInst self.follower
  ok e.ch

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::group]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.group
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) :
  Result group.Group
  := do
  let e ← prepare.Prepare.impl.early prepareProgramInst self.follower
  ok e.ch.group

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::live]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.live
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) (i : Std.Usize) :
  Result (Slice moulin_core.field.Fq)
  := do
  let e ← prepare.Prepare.impl.early prepareProgramInst self.follower
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      e.audit.live i
  let i1 ← moulin_core.dist.COORDINATES * c
  let i2 ← c + 1#usize
  let i3 ← moulin_core.dist.COORDINATES * i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    moulin_core.field.Fq) self.rounded { start := i1, «end» := i3 }

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::images]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.Preparing.images_loop.body
  {P : Type} (prepareProgramInst : prepare.Program P) (g : group.Group)
  (i : Std.Usize) (a : Array Std.Usize 2#usize) (i1 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v5 : alloc.vec.Vec wire.Reply) (v6 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v7 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (images : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done images)
  | some i2 =>
    let s1 ←
      coordinator.Preparing.live prepareProgramInst
        {
          task :=
            {
              group := g,
              attempts := i,
              extra := a,
              audits := i1,
              params := p,
              sealed := b,
              parts := v
            },
          on := s,
          follower := p1,
          strings := a1,
          nonces := v1,
          seeds := v2,
          commitments := v3,
          digests := v4,
          replies := v5,
          rounded := v6,
          desk := d,
          due := v7,
          ended := b1
        } i2
    let v8 ← packed.desk.Desk.plus_nonce d i2 s1
    let s2 := alloc.vec.Vec.deref v8
    let s3 ← sign.image s.key s2
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s3
    let s4 := alloc.vec.Vec.deref v9
    let images1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fq.Insts.CoreCloneClone
        images s4
    ok (cont (iter1, images1))

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::images]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.Preparing.images_loop
  {P : Type} (prepareProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.Usize 2#usize) (i1 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v5 : alloc.vec.Vec wire.Reply) (v6 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v7 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (images : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, images1) => coordinator.Preparing.images_loop.body
      prepareProgramInst g i a i1 p b v s p1 a1 v1 v2 v3 v4 v5 v6 d v7 b1 iter1
      images1)
    (iter, images)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::images]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.images
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let images ←
    coordinator.Preparing.images_loop prepareProgramInst
      { start := 0#usize, «end» := self.task.attempts } self.task.group
      self.task.attempts self.task.extra self.task.audits self.task.params
      self.task.sealed self.task.parts self.on self.follower self.strings
      self.nonces self.seeds self.commitments self.digests self.replies
      self.rounded self.desk self.due self.ended (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let s := alloc.vec.Vec.deref images
  moulin_core.pack.write_values
    moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::early]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.Preparing.early_loop.body
  (fields : Slice wire.Field) (cuts : alloc.vec.Vec wire.Cut)
  (round : Std.Usize) (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize))) (Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b, v, v1, v2, digests))
  | some j =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Cut) cuts
        j
    let i := Slice.len fields
    let a ← coordinator.digest c i
    let digests1 ← alloc.vec.Vec.push digests a
    if round = 1#usize
    then
      let c1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Cut)
          cuts j
      let s ← wire.Cut.at c1 0#usize
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let v4 ← alloc.vec.Vec.push v v3
      if b
      then ok (cont (iter1, true, v4, v1, v2, digests1))
      else
        let c2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Cut)
            cuts j
        let s1 ← wire.Cut.at c2 2#usize
        let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let v6 ← alloc.vec.Vec.push v1 v5
        ok (cont (iter1, false, v4, v6, v2, digests1))
    else
      if round = 2#usize
      then
        let c1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Cut)
            cuts j
        let i1 := Slice.len fields
        let i2 ← i1 - 2#usize
        let i3 ← 2#usize * i2
        let s ← wire.Cut.at c1 i3
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let v4 ← alloc.vec.Vec.push v2 v3
        if b
        then
          let c2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              wire.Cut) cuts j
          let i4 := Slice.len fields
          let i5 ← i4 - 3#usize
          let i6 ← 2#usize * i5
          let s1 ← wire.Cut.at c2 i6
          let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          let v6 ← alloc.vec.Vec.push v1 v5
          ok (cont (iter1, true, v, v6, v4, digests1))
        else ok (cont (iter1, false, v, v1, v4, digests1))
      else ok (cont (iter1, b, v, v1, v2, digests1))

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::early]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.Preparing.early_loop
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fields : Slice wire.Field)
  (cuts : alloc.vec.Vec wire.Cut) (round : Std.Usize)
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, b1, v3, v4, v5, digests1) =>
      coordinator.Preparing.early_loop.body fields cuts round iter1 b1 v3 v4 v5
      digests1)
    (iter, b, v, v1, v2, digests)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::early]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.early
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) (fields : Slice wire.Field)
  (cuts : alloc.vec.Vec wire.Cut) :
  Result ((core.result.Result wire.Reply coordinator.Failure) ×
    (coordinator.Preparing P))
  := do
  let i := alloc.vec.Vec.len self.digests
  let round ← i + 1#usize
  let i1 := alloc.vec.Vec.len cuts
  let (b, v, v1, v2, digests) ←
    coordinator.Preparing.early_loop { start := 0#usize, «end» := i1 }
      self.task.sealed self.nonces self.seeds self.commitments fields cuts
      round (alloc.vec.Vec.new (Array Std.U8 64#usize))
  let v3 ← alloc.vec.Vec.push self.digests digests
  let e ← prepare.Prepare.impl.early prepareProgramInst self.follower
  if round = 3#usize
  then
    let s := alloc.vec.Vec.deref cuts
    let v4 ← group.Group.rounders self.task.group
    let s1 := alloc.vec.Vec.deref v4
    let i2 ← rounding.candidates { self.task with sealed := b }
    let i3 ← moulin_core.dist.COORDINATES * i2
    let v5 ← moulin_core.pack.Vector.values_q i3
    let v6 ←
      wire.sum moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s s1 4#usize
        0#usize v5
    let s2 := alloc.vec.Vec.deref cuts
    let (o, d) ← packed.desk.Desk.give self.desk e round s2
    match o with
    | none =>
      ok (core.result.Result.Err coordinator.Failure.Disclose,
        {
          self
            with
            task := { self.task with sealed := b },
            nonces := v,
            seeds := v1,
            commitments := v2,
            digests := v3,
            rounded := v6,
            desk := d
        })
    | some p =>
      let (clear, given) := p
      let (group1, d1, word) ←
        if round = 2#usize
        then
          do
          let i4 ← round - 2#usize
          let a ← Array.index_usize self.strings i4
          let a1 ←
            ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
          let s3 ← lift (Array.to_slice a1)
          let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
          ok (self.task.group, d, word1)
        else
          if round = 3#usize
          then
            do
            let i4 ← round - 2#usize
            let a ← Array.index_usize self.strings i4
            let a1 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                a
            let s3 ← lift (Array.to_slice a1)
            let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
            ok (self.task.group, d, word1)
          else
            do
            let i4 ←
              if self.task.group.k = 0#usize
              then ok 4#usize
              else ok 7#usize
            let v7 ←
              if round = i4
              then
                coordinator.Preparing.images prepareProgramInst
                  {
                    self
                      with
                      task := { self.task with sealed := b },
                      nonces := v,
                      seeds := v1,
                      commitments := v2,
                      digests := v3,
                      rounded := v6,
                      desk := d
                  }
              else ok clear
            ok (self.task.group, d, v7)
      let s3 := alloc.vec.Vec.deref cuts
      let s4 ← lift (Array.to_slice (Array.make 1#usize [ word ]))
      let s5 := alloc.vec.Vec.deref given
      let r ← wire.reply fields group1 s3 s4 s5
      ok (core.result.Result.Ok r,
        {
          self
            with
            task := { self.task with group := group1, sealed := b },
            nonces := v,
            seeds := v1,
            commitments := v2,
            digests := v3,
            rounded := v6,
            desk := d1
        })
  else
    if round = 4#usize
    then
      let found ← select.Findings.Insts.CoreDefaultDefault.default
      let s := alloc.vec.Vec.deref v
      let s1 := alloc.vec.Vec.deref v1
      let s2 := alloc.vec.Vec.deref cuts
      let v4 ← rounding.Audit.false_seeds e.audit self.task.group s s1 s2
      let s3 := alloc.vec.Vec.deref v4
      let v5 ← group.Group.points self.task.group s3
      let b1 ← alloc.vec.Vec.is_empty Global v5
      if b1
      then
        let s4 := alloc.vec.Vec.deref self.rounded
        let s5 := alloc.vec.Vec.deref cuts
        let b2 ← rounding.Audit.passes e.audit self.task.group e.dithers s4 s5
        if b2
        then
          let s6 := alloc.vec.Vec.deref cuts
          let (o, d) ← packed.desk.Desk.give self.desk e round s6
          match o with
          | none =>
            ok (core.result.Result.Err coordinator.Failure.Disclose,
              {
                self
                  with
                  task := { self.task with sealed := b },
                  nonces := v,
                  seeds := v1,
                  commitments := v2,
                  digests := v3,
                  desk := d
              })
          | some p =>
            let (clear, given) := p
            let (group1, d1, word) ←
              if round = 2#usize
              then
                do
                let i2 ← round - 2#usize
                let a ← Array.index_usize self.strings i2
                let a1 ←
                  ct.open (Array.Insts.CoreMarkerCopy 64#usize
                    core.marker.CopyU8) a
                let s7 ← lift (Array.to_slice a1)
                let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
                ok (self.task.group, d, word1)
              else
                if round = 3#usize
                then
                  do
                  let i2 ← round - 2#usize
                  let a ← Array.index_usize self.strings i2
                  let a1 ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a
                  let s7 ← lift (Array.to_slice a1)
                  let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
                  ok (self.task.group, d, word1)
                else
                  do
                  let i2 ←
                    if self.task.group.k = 0#usize
                    then ok 4#usize
                    else ok 7#usize
                  let v6 ←
                    if round = i2
                    then
                      coordinator.Preparing.images prepareProgramInst
                        {
                          self
                            with
                            task := { self.task with sealed := b },
                            nonces := v,
                            seeds := v1,
                            commitments := v2,
                            digests := v3,
                            desk := d
                        }
                    else ok clear
                  ok (self.task.group, d, v6)
            let s7 := alloc.vec.Vec.deref cuts
            let s8 ← lift (Array.to_slice (Array.make 1#usize [ word ]))
            let s9 := alloc.vec.Vec.deref given
            let r ← wire.reply fields group1 s7 s8 s9
            ok (core.result.Result.Ok r,
              {
                self
                  with
                  task := { self.task with group := group1, sealed := b },
                  nonces := v,
                  seeds := v1,
                  commitments := v2,
                  digests := v3,
                  desk := d1
              })
        else
          ok (core.result.Result.Err coordinator.Failure.Disclose,
            {
              self
                with
                task := { self.task with sealed := b },
                nonces := v,
                seeds := v1,
                commitments := v2,
                digests := v3
            })
      else
        ok (core.result.Result.Err (coordinator.Failure.Found
          { found with cheaters := v5 }),
          {
            self
              with
              task := { self.task with sealed := b },
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v3
          })
    else
      let s := alloc.vec.Vec.deref cuts
      let (o, d) ← packed.desk.Desk.give self.desk e round s
      match o with
      | none =>
        ok (core.result.Result.Err coordinator.Failure.Disclose,
          {
            self
              with
              task := { self.task with sealed := b },
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v3,
              desk := d
          })
      | some p =>
        let (clear, given) := p
        let (group1, d1, word) ←
          if round = 2#usize
          then
            do
            let i2 ← round - 2#usize
            let a ← Array.index_usize self.strings i2
            let a1 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                a
            let s1 ← lift (Array.to_slice a1)
            let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
            ok (self.task.group, d, word1)
          else
            if round = 3#usize
            then
              do
              let i2 ← round - 2#usize
              let a ← Array.index_usize self.strings i2
              let a1 ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) a
              let s1 ← lift (Array.to_slice a1)
              let word1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
              ok (self.task.group, d, word1)
            else
              do
              let i2 ←
                if self.task.group.k = 0#usize
                then ok 4#usize
                else ok 7#usize
              let v4 ←
                if round = i2
                then
                  coordinator.Preparing.images prepareProgramInst
                    {
                      self
                        with
                        task := { self.task with sealed := b },
                        nonces := v,
                        seeds := v1,
                        commitments := v2,
                        digests := v3,
                        desk := d
                    }
                else ok clear
              ok (self.task.group, d, v4)
        let s1 := alloc.vec.Vec.deref cuts
        let s2 ← lift (Array.to_slice (Array.make 1#usize [ word ]))
        let s3 := alloc.vec.Vec.deref given
        let r ← wire.reply fields group1 s1 s2 s3
        ok (core.result.Result.Ok r,
          {
            self
              with
              task := { self.task with group := group1, sealed := b },
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v3,
              desk := d1
          })

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop body 1:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.Preparing.turn_loop0_loop0.body
  (known : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Attempt)
    sign.Attempt)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempt)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) attempt.public k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) known k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) attempt.public k
    let v := index_mut_back f2
    ok (cont (iter1, { attempt with «public» := v }))

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop 1:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.Preparing.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt)
  (known : alloc.vec.Vec moulin_core.field.Fq) :
  Result sign.Attempt
  := do
  loop
    (fun (iter1, attempt1) => coordinator.Preparing.turn_loop0_loop0.body known
      iter1 attempt1)
    (iter, attempt)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop body 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.Preparing.turn_loop0.body
  {P : Type} (prepareProgramInst : prepare.Program P) (t : committee.Task)
  (s : committee.Shared) (p : prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec wire.Reply) (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v6 : alloc.vec.Vec Std.U8) (b : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (v7 : alloc.vec.Vec (Option sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option sign.Attempt))) (alloc.vec.Vec (Option sign.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v7)
  | some i =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) v7 i
    match o1 with
    | none => let v8 := index_mut_back none
              ok (cont (iter1, v8))
    | some attempt =>
      let s1 ←
        coordinator.Preparing.live prepareProgramInst
          {
            task := t,
            on := s,
            follower := p,
            strings := a,
            nonces := v,
            seeds := v1,
            commitments := v2,
            digests := v3,
            replies := v4,
            rounded := v5,
            desk := d,
            due := v6,
            ended := b
          } i
      let known ← packed.desk.Desk.plus_nonce d i s1
      let i1 ← moulin_core.fips.LEN_L
      let attempt1 ←
        coordinator.Preparing.turn_loop0_loop0
          { start := 0#usize, «end» := i1 } attempt known
      let v8 := index_mut_back (some attempt1)
      ok (cont (iter1, v8))

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop 0:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.Preparing.turn_loop0
  {P : Type} (prepareProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (t : committee.Task)
  (s : committee.Shared) (p : prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec wire.Reply) (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v6 : alloc.vec.Vec Std.U8) (b : Bool)
  (v7 : alloc.vec.Vec (Option sign.Attempt)) :
  Result (alloc.vec.Vec (Option sign.Attempt))
  := do
  loop
    (fun (iter1, v8) => coordinator.Preparing.turn_loop0.body
      prepareProgramInst t s p a v v1 v2 v3 v4 v5 d v6 b iter1 v8)
    (iter, v7)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop body 3:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.Preparing.turn_loop1_loop0.body
  (known : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Attempt)
    sign.Attempt)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempt)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) attempt.public k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) known k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) attempt.public k
    let v := index_mut_back f2
    ok (cont (iter1, { attempt with «public» := v }))

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop 3:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.Preparing.turn_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (attempt : sign.Attempt)
  (known : alloc.vec.Vec moulin_core.field.Fq) :
  Result sign.Attempt
  := do
  loop
    (fun (iter1, attempt1) => coordinator.Preparing.turn_loop1_loop0.body known
      iter1 attempt1)
    (iter, attempt)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop body 2:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.coordinator.Preparing.turn_loop1.body
  {P : Type} (prepareProgramInst : prepare.Program P) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (v11 : alloc.vec.Vec (Option sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option sign.Attempt))) (alloc.vec.Vec (Option sign.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v11)
  | some i6 =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) v11 i6
    match o1 with
    | none => let v12 := index_mut_back none
              ok (cont (iter1, v12))
    | some attempt =>
      let s1 ←
        coordinator.Preparing.live prepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            desk := d,
            due := v10,
            ended := b1
          } i6
      let known ← packed.desk.Desk.plus_nonce d i6 s1
      let i7 ← moulin_core.fips.LEN_L
      let attempt1 ←
        coordinator.Preparing.turn_loop1_loop0
          { start := 0#usize, «end» := i7 } attempt known
      let v12 := index_mut_back (some attempt1)
      ok (cont (iter1, v12))

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]: loop 2:
    Source: 'moulin/majority/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority.coordinator.Preparing.turn_loop1
  {P : Type} (prepareProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (v11 : alloc.vec.Vec (Option sign.Attempt)) :
  Result (alloc.vec.Vec (Option sign.Attempt))
  := do
  loop
    (fun (iter1, v12) => coordinator.Preparing.turn_loop1.body
      prepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s p1 a1 v4 v5 v6
      v7 v8 v9 d v10 b1 iter1 v12)
    (iter, v11)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::turn]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.turn
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn sign.Batch)
    coordinator.Failure) × (coordinator.Preparing P))
  := do
  let e ← prepare.Prepare.impl.early prepareProgramInst self.follower
  let s ← channel.Channel.impl.fields e.ch
  let fields ← alloc.slice.Slice.to_vec wire.Field.Insts.CoreCloneClone s
  let g ← coordinator.Preparing.group prepareProgramInst self
  let group1 ← group.Group.Insts.CoreCloneClone.clone g
  let early ← prepare.Prepare.is_early prepareProgramInst self.follower
  let s1 := alloc.vec.Vec.deref fields
  let s2 := alloc.vec.Vec.deref self.task.group.old
  let r ← coordinator.take s1 group1 s2 messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if early
    then
      let s3 := alloc.vec.Vec.deref fields
      let (r1, self1) ←
        coordinator.Preparing.early prepareProgramInst self s3 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← wire.Reply.shared val1
        let s4 := alloc.vec.Vec.deref v
        let (r2, p) ←
          prepare.Prepare.round prepareProgramInst self1.follower s4
        match r2 with
        | core.result.Result.Ok s5 =>
          match s5 with
          | Step.Send _ =>
            let b ← prepare.Prepare.is_early prepareProgramInst p
            if b
            then
              let r3 ← wire.Reply.Insts.CoreCloneClone.clone val1
              let v1 ← alloc.vec.Vec.push self1.replies r3
              ok (core.result.Result.Ok (coordinator.Turn.Reply val1),
                { self1 with follower := p, replies := v1 })
            else
              ok (core.result.Result.Ok (coordinator.Turn.Reply val1),
                {
                  self1
                    with
                    follower := p, replies := (alloc.vec.Vec.new wire.Reply)
                })
          | Step.Done o _ =>
            match o with
            | none =>
              let b ← prepare.Prepare.is_early prepareProgramInst p
              if b
              then
                let r3 ← wire.Reply.Insts.CoreCloneClone.clone val1
                let v1 ← alloc.vec.Vec.push self1.replies r3
                ok (core.result.Result.Ok (coordinator.Turn.Reply val1),
                  { self1 with follower := p, replies := v1 })
              else
                ok (core.result.Result.Ok (coordinator.Turn.Reply val1),
                  {
                    self1
                      with
                      follower := p, replies := (alloc.vec.Vec.new wire.Reply)
                  })
            | some batch =>
              let i := alloc.vec.Vec.len batch.attempts
              let v1 ←
                coordinator.Preparing.turn_loop0 prepareProgramInst
                  { start := 0#usize, «end» := i } self1.task self1.on p
                  self1.strings self1.nonces self1.seeds self1.commitments
                  self1.digests self1.replies self1.rounded self1.desk
                  self1.due self1.ended batch.attempts
              ok (core.result.Result.Ok (coordinator.Turn.Done
                { batch with attempts := v1 } val1),
                { self1 with follower := p })
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err coordinator.Failure.Disclose,
            { self1 with follower := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Turn sign.Batch) (core.convert.FromSame
            coordinator.Failure) residual
        ok (r2, self1)
    else
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          fields 0#usize
      let s3 := alloc.vec.Vec.deref val
      let (r1, v) ← coordinator.consistent f group1 s3 self.due
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 := alloc.vec.Vec.deref fields
        let s5 := alloc.vec.Vec.deref val
        let s6 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        let s7 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        let out ← wire.reply s4 group1 s5 s6 s7
        let v1 ← wire.Reply.shared out
        let s8 := alloc.vec.Vec.deref v1
        let (r2, p) ← prepare.Prepare.round prepareProgramInst self.follower s8
        match r2 with
        | core.result.Result.Ok s9 =>
          match s9 with
          | Step.Send _ =>
            let b ← prepare.Prepare.is_early prepareProgramInst p
            if b
            then
              let r3 ← wire.Reply.Insts.CoreCloneClone.clone out
              let v2 ← alloc.vec.Vec.push self.replies r3
              ok (core.result.Result.Ok (coordinator.Turn.Reply out),
                { self with follower := p, replies := v2, due := v })
            else
              ok (core.result.Result.Ok (coordinator.Turn.Reply out),
                {
                  self
                    with
                    follower := p,
                    replies := (alloc.vec.Vec.new wire.Reply),
                    due := v
                })
          | Step.Done o _ =>
            match o with
            | none =>
              let b ← prepare.Prepare.is_early prepareProgramInst p
              if b
              then
                let r3 ← wire.Reply.Insts.CoreCloneClone.clone out
                let v2 ← alloc.vec.Vec.push self.replies r3
                ok (core.result.Result.Ok (coordinator.Turn.Reply out),
                  { self with follower := p, replies := v2, due := v })
              else
                ok (core.result.Result.Ok (coordinator.Turn.Reply out),
                  {
                    self
                      with
                      follower := p,
                      replies := (alloc.vec.Vec.new wire.Reply),
                      due := v
                  })
            | some batch =>
              let i := alloc.vec.Vec.len batch.attempts
              let v2 ←
                coordinator.Preparing.turn_loop1 prepareProgramInst
                  { start := 0#usize, «end» := i } self.task.group.kind
                  self.task.group.old self.task.group.new self.task.group.f
                  self.task.group.new_f self.task.group.k
                  self.task.group.holders self.task.group.joining
                  self.task.attempts self.task.extra self.task.audits
                  self.task.params self.task.sealed self.task.parts self.on p
                  self.strings self.nonces self.seeds self.commitments
                  self.digests self.replies self.rounded self.desk v 
                  self.ended batch.attempts
              ok (core.result.Result.Ok (coordinator.Turn.Done
                { batch with attempts := v2 } out),
                { self with follower := p, due := v })
        | core.result.Result.Err abort =>
          ok (core.result.Result.Err (coordinator.Failure.Abort abort),
            { self with follower := p, due := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Turn sign.Batch) (core.convert.FromSame
            coordinator.Failure) residual
        ok (r2, { self with due := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Turn sign.Batch) (core.convert.FromSame
        coordinator.Failure) residual
    ok (r1, self)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::round]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.round
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn sign.Batch)
    coordinator.Failure) × (coordinator.Preparing P))
  := do
  if self.ended
  then
    ok (core.result.Result.Err (coordinator.Failure.Abort Abort.OutOfTurn),
      self)
  else
    let (turn, self1) ←
      coordinator.Preparing.turn prepareProgramInst self messages
    let (self2, turn1, b) ←
      match turn with
      | core.result.Result.Ok t =>
        do
        let b1 : Bool ←
          match t with
          | coordinator.Turn.Reply _ => ok true
          | coordinator.Turn.Done _ _ => ok false
        ok (self1, turn, b1)
      | core.result.Result.Err _ => ok (self1, turn, false)
    ok (turn1, { self2 with ended := (¬ b) })

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Online}::on]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Online.on
  (follower : sign.Signing) (set : Slice Std.U8) :
  Result coordinator.Online
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 set
  ok { follower, set := v, due := (alloc.vec.Vec.new Std.U8), ended := false }

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Online}::start]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Online.start
  (batch : sign.Batch) (set : Slice Std.U8) (numbers : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result (coordinator.Online × (alloc.vec.Vec Std.U8))
    Abort) × sign.Batch)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let request ← sign.Batch.request batch numbers message s
  let s1 := alloc.vec.Vec.deref request
  let (r, batch1) ← sign.Batch.sign batch s1 message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s2, _) := val
    let o ← coordinator.Online.on s2 set
    ok (core.result.Result.Ok (o, request), batch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Online × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
    ok (r1, batch1)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Online}::channel]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Online.channel
  (self : coordinator.Online) : Result channel.Channel := do
  ok self.follower.ch

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Online}::live]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Online.live
  (self : coordinator.Online) : Result Std.Usize := do
  sign.Signing.impl.live self.follower

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Online}::turn]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Online.turn
  (self : coordinator.Online) (batch : sign.Batch)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) coordinator.Failure) × coordinator.Online)
  := do
  let s ← channel.Channel.impl.fields self.follower.ch
  let fields ← alloc.slice.Slice.to_vec wire.Field.Insts.CoreCloneClone s
  let group1 ← group.Group.Insts.CoreCloneClone.clone self.follower.ch.group
  let s1 := alloc.vec.Vec.deref fields
  let s2 := alloc.vec.Vec.deref self.set
  let r ← coordinator.take s1 group1 s2 messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields 0#usize
    let s3 := alloc.vec.Vec.deref val
    let (r1, v) ← coordinator.consistent f group1 s3 self.due
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
          fields 0#usize
      let b ←
        wire.Route.Insts.CoreCmpPartialEqRoute.eq f1.route wire.Route.Tell
      if b
      then
        let c ← channel.Channel.close self.follower.ch
        let s4 := alloc.vec.Vec.deref val1
        let v1 ←
          moulin_core.pack.read_values
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s4
        let s5 := alloc.vec.Vec.deref v1
        let v2 ←
          sign.Signing.signatures { self.follower with ch := c } batch s5
        let r2 ← wire.Reply.Insts.CoreDefaultDefault.default
        ok (core.result.Result.Ok (coordinator.Turn.Done v2 r2),
          { self with follower := { self.follower with ch := c }, due := v })
      else
        let s4 := alloc.vec.Vec.deref fields
        let s5 := alloc.vec.Vec.deref val
        let s6 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        let s7 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        let out ← wire.reply s4 group1 s5 s6 s7
        let v1 ← wire.Reply.shared out
        let s8 := alloc.vec.Vec.deref v1
        let (r2, s9) ← sign.Signing.round self.follower batch s8
        match r2 with
        | core.result.Result.Ok _ =>
          let i ←
            coordinator.Online.live { self with follower := s9, due := v }
          if i = 0#usize
          then
            ok (core.result.Result.Ok (coordinator.Turn.Done (alloc.vec.Vec.new
              (alloc.vec.Vec Std.U8)) out),
              { self with follower := s9, due := v })
          else
            ok (core.result.Result.Ok (coordinator.Turn.Reply out),
              { self with follower := s9, due := v })
        | core.result.Result.Err abort =>
          ok (core.result.Result.Err (coordinator.Failure.Abort abort),
            { self with follower := s9, due := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Turn (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame coordinator.Failure) residual
      ok (r2, { self with due := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Turn (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame coordinator.Failure) residual
    ok (r1, self)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Online}::round]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Online.round
  (self : coordinator.Online) (batch : sign.Batch)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) coordinator.Failure) × coordinator.Online)
  := do
  if self.ended
  then
    ok (core.result.Result.Err (coordinator.Failure.Abort Abort.OutOfTurn),
      self)
  else
    let b ← sign.Signing.belongs self.follower batch
    if b
    then
      let (turn, self1) ← coordinator.Online.turn self batch messages
      let (self2, turn1, b1) ←
        match turn with
        | core.result.Result.Ok t =>
          do
          let b2 : Bool ←
            match t with
            | coordinator.Turn.Reply _ => ok true
            | coordinator.Turn.Done _ _ => ok false
          ok (self1, turn, b2)
        | core.result.Result.Err _ => ok (self1, turn, false)
      ok (turn1, { self2 with ended := (¬ b1) })
    else
      ok (core.result.Result.Err (coordinator.Failure.Abort Abort.OutOfTurn),
        self)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Keying}::keygen]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Keying.keygen
  (committee1 : committee.Committee) :
  Result (coordinator.Keying × (alloc.vec.Vec Std.U8))
  := do
  let kg ← keygen.KeyGen.follow committee1
  let t ← committee.Task.keygen committee1
  let v ← committee.Task.write t
  ok (coordinator.Keying.KeyGen kg, v)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Keying}::reshare]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Keying.reshare
  («from» : committee.Shared) (set : Slice Std.U8) («to» : committee.Committee)
  :
  Result (Option (coordinator.Keying × (alloc.vec.Vec Std.U8)))
  := do
  let o ← committee.Task.reshare «from» set «to»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r ← reshare.Reshare.follow val «from» «to»
    let v ← committee.Task.write val
    ok (some (coordinator.Keying.Reshare r, v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (coordinator.Keying × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Keying}::relay]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Keying.relay
  (ch : channel.Channel) (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result wire.Reply Abort)
  := do
  let fields ← channel.Channel.impl.fields ch
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let r ← coordinator.take fields ch.group s messages
  match r with
  | core.result.Result.Ok cuts =>
    let f ← Slice.index_usize fields 0#usize
    let s1 := alloc.vec.Vec.deref cuts
    let b ← coordinator.spread_fits f ch.group s1
    let r1 ← require b Abort.Inconsistent
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref cuts
      let s3 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      let s4 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
      let r2 ← wire.reply fields ch.group s2 s3 s4
      ok (core.result.Result.Ok r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        wire.Reply (core.convert.FromSame Abort) residual
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Missing)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Keying}::turn]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Keying.turn
  (self : coordinator.Keying)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result (coordinator.Keying × (coordinator.Turn
    committee.Shared)) Abort)
  := do
  match self with
  | coordinator.Keying.KeyGen follower =>
    let r ← coordinator.Keying.relay follower.ch messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← wire.Reply.shared val
      let s := alloc.vec.Vec.deref v
      let a := Array.repeat 64#usize 0#u8
      let (r1, follower1) ← keygen.KeyGen.round follower s a
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | Step.Send _ =>
          ok (core.result.Result.Ok (coordinator.Keying.KeyGen follower1,
            coordinator.Turn.Reply val))
        | Step.Done share _ =>
          ok (core.result.Result.Ok (coordinator.Keying.Stored share.public
            follower1.ch, coordinator.Turn.Reply val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Keying × (coordinator.Turn committee.Shared))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Keying × (coordinator.Turn committee.Shared))
        (core.convert.FromSame Abort) residual
  | coordinator.Keying.Reshare follower =>
    let r ← coordinator.Keying.relay follower.ch messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← wire.Reply.shared val
      let s := alloc.vec.Vec.deref v
      let (r1, follower1) ← reshare.Reshare.round follower s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | Step.Send _ =>
          ok (core.result.Result.Ok (coordinator.Keying.Reshare follower1,
            coordinator.Turn.Reply val))
        | Step.Done o _ =>
          match o with
          | none =>
            ok (core.result.Result.Ok (coordinator.Keying.Reshare follower1,
              coordinator.Turn.Reply val))
          | some share =>
            ok (core.result.Result.Ok (coordinator.Keying.Stored share.public
              follower1.ch, coordinator.Turn.Reply val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Keying × (coordinator.Turn committee.Shared))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Keying × (coordinator.Turn committee.Shared))
        (core.convert.FromSame Abort) residual
  | coordinator.Keying.Stored shared ch =>
    let r ← coordinator.Keying.relay ch messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (coordinator.Keying.Ended,
        coordinator.Turn.Done shared val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Keying × (coordinator.Turn committee.Shared))
        (core.convert.FromSame Abort) residual
  | coordinator.Keying.Ended => ok (core.result.Result.Err Abort.OutOfTurn)

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Keying}::round]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Keying.round
  (self : coordinator.Keying)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn committee.Shared) Abort) ×
    coordinator.Keying)
  := do
  let (k, self1) := core.mem.replace self coordinator.Keying.Ended
  let r ← coordinator.Keying.turn k messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (next, turn) := val
    ok (core.result.Result.Ok turn, next)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Turn committee.Shared) (core.convert.FromSame Abort)
        residual
    ok (r1, self1)

end moulin_majority
