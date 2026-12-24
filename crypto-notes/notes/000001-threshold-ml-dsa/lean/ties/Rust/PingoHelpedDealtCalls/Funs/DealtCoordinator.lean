-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealtCalls.Types
import Rust.PingoHelpedDealtCalls.Models
import Rust.Pingo.Models
import Rust.PingoHelpedDealtCalls.Funs.KeyDealt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Dealing]

/-- [glaze_helped::dealt::coordinator::lengths]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.lengths_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some i =>
    let v ← Slice.index_usize replies i
    let i1 := alloc.vec.Vec.len v
    ok (cont (iter1, fine && (i1 = len)))

/-- [glaze_helped::dealt::coordinator::lengths]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.lengths_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => dealt.coordinator.lengths_loop.body replies len
      iter1 fine1)
    (iter, fine)

/-- [glaze_helped::dealt::coordinator::lengths]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.lengths
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (len : Std.Usize) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let i := Slice.len replies
  let i1 := Slice.len replies
  let fine ←
    dealt.coordinator.lengths_loop { start := 0#usize, «end» := i1 } replies
      len (i = count)
  if fine
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err pingo.Abort.Malformed)

/-- [glaze_helped::dealt::coordinator::hand_one]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.hand_one_loop.body
  (reply : Slice Std.U8) (p : Std.Usize) (len : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != p
    then
      let (v, index_mut_back) ← Slice.index_mut_usize out j
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := len }
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      let out1 := index_mut_back v1
      let (v2, index_mut_back1) ← Slice.index_mut_usize out1 j
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) parts j
      let s1 := alloc.vec.Vec.deref v3
      let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s1
      let s2 := index_mut_back1 v4
      ok (cont (iter1, s2))
    else ok (cont (iter1, out))

/-- [glaze_helped::dealt::coordinator::hand_one]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.hand_one_loop
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (p : Std.Usize) (len : Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => dealt.coordinator.hand_one_loop.body reply p len
      parts iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::coordinator::hand_one]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.hand_one
  (reply : Slice Std.U8) (deal : dealt.deal.Deal) (p : Std.Usize)
  (len : Std.Usize) (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (alloc.vec.Vec
    Std.U8)))
  := do
  let i := Slice.len reply
  let i1 ← dealt.deal.Deal.listing_len deal
  let i2 ← len + i1
  if i != i2
  then ok (core.result.Result.Err pingo.Abort.Malformed, out)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := len }
    let r ← dealt.deal.Deal.parts deal s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, parts) := val
      let i3 := Slice.len out
      let out1 ←
        dealt.coordinator.hand_one_loop { start := 0#usize, «end» := i3 } reply
          p len out parts
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r1, out)

/-- [glaze_helped::dealt::coordinator::hand_all]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.hand_all_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (deals : Slice dealt.deal.Deal)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (common : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec Std.U8)))
    ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), common, out))
  | some p =>
    let v ← Slice.index_usize replies p
    let s := alloc.vec.Vec.deref v
    let d ← Slice.index_usize deals p
    let (r, out1) ← dealt.coordinator.hand_one s d p len out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v1 ← Slice.index_usize replies p
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v1 { «end» := len }
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let common1 ← alloc.vec.Vec.push common v2
      ok (cont (iter1, common1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, common, out1))

/-- [glaze_helped::dealt::coordinator::hand_all]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.hand_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (deals : Slice dealt.deal.Deal)
  (len : Std.Usize) (common : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, common1, out1) => dealt.coordinator.hand_all_loop.body replies
      deals len iter1 common1 out1)
    (iter, common, out)

/-- [glaze_helped::dealt::coordinator::hand_all]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.hand_all
  (replies : Slice (alloc.vec.Vec Std.U8)) (deals : Slice dealt.deal.Deal)
  (len : Std.Usize) (common : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len deals
  dealt.coordinator.hand_all_loop { start := 0#usize, «end» := i } replies
    deals len common out

/-- [glaze_helped::dealt::coordinator::hand]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.hand
  (replies : Slice (alloc.vec.Vec Std.U8)) (deals : Slice dealt.deal.Deal)
  (len : Std.Usize) (head : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) pingo.Abort)
  := do
  let i := Slice.len replies
  let i1 := Slice.len deals
  if i != i1
  then ok (core.result.Result.Err pingo.Abort.Malformed)
  else
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 head
    let i2 := Slice.len deals
    let out ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (r, common, s1) ←
      dealt.coordinator.hand_all replies deals len (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8)) s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let out1 := deref_mut_back s1
      ok (core.result.Result.Ok (common, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
        Std.U8))) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::coordinator::joined]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.joined_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::coordinator::joined]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.coordinator.joined_loop.body parts iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::coordinator::joined]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.joined
  (parts : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len parts
  dealt.coordinator.joined_loop { start := 0#usize, «end» := i } parts
    (alloc.vec.Vec.new Std.U8)

/-- [glaze_helped::dealt::coordinator::add_cells]: loop body 1:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.add_cells_loop0_loop0.body
  (bits : Std.U32) (cells : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some x =>
    let i ← Slice.index_usize sum x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cells
        x
    let i2 ← i + i1
    let i3 ← 1#u32 <<< bits
    let i4 ← i3 - 1#u32
    let i5 ← lift (i2 &&& i4)
    let s ← Slice.update sum x i5
    ok (cont (iter1, s))

/-- [glaze_helped::dealt::coordinator::add_cells]: loop 1:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.add_cells_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (sum : Slice Std.U32) (cells : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => dealt.coordinator.add_cells_loop0_loop0.body bits
      cells iter1 sum1)
    (iter, sum)

/-- [glaze_helped::dealt::coordinator::add_cells]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.add_cells_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (cms : alloc.vec.Vec Std.U8)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Slice Std.U32)) ((core.result.Result Unit pingo.Abort) ×
    (alloc.vec.Vec Std.U8) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), cms, sum))
  | some p =>
    let v ← Slice.index_usize replies p
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 64#usize }
    let cms1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cms s
    let v1 ← Slice.index_usize replies p
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := 64#usize }
    let i := Slice.len sum
    let r ← pingo.wire.unpack s1 bits i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 := Slice.len sum
      let sum1 ←
        dealt.coordinator.add_cells_loop0_loop0
          { start := 0#usize, «end» := i1 } bits sum val
      ok (cont (iter1, cms1, sum1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, cms1, sum))

/-- [glaze_helped::dealt::coordinator::add_cells]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.add_cells_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32)
  (cms : alloc.vec.Vec Std.U8) (sum : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice Std.U32))
  := do
  loop
    (fun (iter1, cms1, sum1) => dealt.coordinator.add_cells_loop0.body replies
      bits iter1 cms1 sum1)
    (iter, cms, sum)

/-- [glaze_helped::dealt::coordinator::add_cells]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.add_cells
  (replies : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32)
  (cms : alloc.vec.Vec Std.U8) (sum : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice Std.U32))
  := do
  let i := Slice.len replies
  dealt.coordinator.add_cells_loop0 { start := 0#usize, «end» := i } replies
    bits cms sum

/-- [glaze_helped::dealt::coordinator::told]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.told
  (head : Slice Std.U8) (approves : Bool) (mu : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 head
  if approves
  then ok out
  else
    let s ← lift (Array.to_slice mu)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [glaze_helped::dealt::coordinator::read_sds]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.read_sds_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (sds : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec
    (Array Std.U8 48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), sds))
  | some p =>
    let v ← Slice.index_usize replies p
    let s := alloc.vec.Vec.deref v
    let r ← pingo.wire.Reader.new s
    let (r1, _) ← pingo.wire.Reader.array 48#usize r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let sds1 ← alloc.vec.Vec.push sds val
      ok (cont (iter1, sds1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r2, sds))

/-- [glaze_helped::dealt::coordinator::read_sds]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.read_sds_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (sds : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (Array Std.U8
    48#usize)))
  := do
  loop
    (fun (iter1, sds1) => dealt.coordinator.read_sds_loop.body replies iter1
      sds1)
    (iter, sds)

/-- [glaze_helped::dealt::coordinator::read_sds]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.read_sds
  (replies : Slice (alloc.vec.Vec Std.U8))
  (sds : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (Array Std.U8
    48#usize)))
  := do
  let i := Slice.len replies
  dealt.coordinator.read_sds_loop { start := 0#usize, «end» := i } replies sds

/-- [glaze_helped::dealt::coordinator::scores_of]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.scores_of_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (scores : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok scores))
  | some p =>
    let v ← Slice.index_usize replies p
    let i ← 2#usize * k
    let i1 ← 2#usize * k
    let i2 ← i1 + 2#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i, «end» := i2 }
    let r ← pingo.wire.Reader.new s
    let (r1, _) ← pingo.wire.Reader.score r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let scores1 ← alloc.vec.Vec.push scores val
      ok (cont (iter1, scores1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U16) (core.convert.FromSame pingo.Abort) residual
      ok (done r2)

/-- [glaze_helped::dealt::coordinator::scores_of]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.scores_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (scores : alloc.vec.Vec Std.U16) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort)
  := do
  loop
    (fun (iter1, scores1) => dealt.coordinator.scores_of_loop.body replies k
      iter1 scores1)
    (iter, scores)

/-- [glaze_helped::dealt::coordinator::scores_of]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.scores_of
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort)
  := do
  let i := Slice.len replies
  let scores := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 := Slice.len replies
  dealt.coordinator.scores_of_loop { start := 0#usize, «end» := i1 } replies k
    scores

/-- [glaze_helped::dealt::coordinator::add_scores]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.add_scores_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let v ← Slice.index_usize replies p
    let i ← 2#usize * k
    let i1 ← 2#usize * k
    let i2 ← i1 + 2#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i, «end» := i2 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::coordinator::add_scores]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.add_scores_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.coordinator.add_scores_loop.body replies k
      iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::coordinator::add_scores]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.add_scores
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  dealt.coordinator.add_scores_loop { start := 0#usize, «end» := i } replies k
    out

/-- [glaze_helped::dealt::coordinator::read_keys]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.read_keys
  (r : pingo.wire.Reader) :
  Result ((core.result.Result (dealt.fp.Ext × dealt.gf.Big) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.array 30#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← dealt.fp.Ext.decode val
    let r3 ← core.option.Option.ok_or o pingo.Abort.Malformed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← pingo.wire.Reader.array 32#usize r2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let o1 ← dealt.gf.Big.decode val2
        let r6 ← core.option.Option.ok_or o1 pingo.Abort.Malformed
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          ok (core.result.Result.Ok (val1, val3), r5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (dealt.fp.Ext × dealt.gf.Big) (core.convert.FromSame pingo.Abort)
              residual
          ok (r7, r5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (dealt.fp.Ext × dealt.gf.Big) (core.convert.FromSame pingo.Abort)
            residual
        ok (r6, r5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (dealt.fp.Ext × dealt.gf.Big) (core.convert.FromSame pingo.Abort)
          residual
      ok (r4, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (dealt.fp.Ext × dealt.gf.Big) (core.convert.FromSame pingo.Abort)
        residual
    ok (r3, r2)

/-- [glaze_helped::dealt::coordinator::add_keys]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.add_keys_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (keys : Slice (dealt.fp.Ext × dealt.gf.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (Slice (dealt.fp.Ext × dealt.gf.Big))) ((core.result.Result Unit
    pingo.Abort) × pingo.wire.Reader × (Slice (dealt.fp.Ext × dealt.gf.Big))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, keys))
  | some m =>
    let (r1, r2) ← dealt.coordinator.read_keys r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (key1, twin) := val
      let (e, _) ← Slice.index_usize keys m
      let e1 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e key1
      let (_, b) ← Slice.index_usize keys m
      let b1 ← dealt.gf.Big.plus b twin
      let s ← Slice.update keys m (e1, b1)
      ok (cont (iter1, r2, s))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, r2, keys))

/-- [glaze_helped::dealt::coordinator::add_keys]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.add_keys_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (keys : Slice (dealt.fp.Ext × dealt.gf.Big)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (dealt.fp.Ext × dealt.gf.Big)))
  := do
  loop
    (fun (iter1, r1, keys1) => dealt.coordinator.add_keys_loop.body iter1 r1
      keys1)
    (iter, r, keys)

/-- [glaze_helped::dealt::coordinator::add_keys]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.add_keys
  (r : pingo.wire.Reader) (keys : Slice (dealt.fp.Ext × dealt.gf.Big)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (dealt.fp.Ext × dealt.gf.Big)))
  := do
  let i := Slice.len keys
  dealt.coordinator.add_keys_loop { start := 0#usize, «end» := i } r keys

/-- [glaze_helped::dealt::coordinator::add_reply]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.add_reply
  (reply : Slice Std.U8) (keys : Slice (dealt.fp.Ext × dealt.gf.Big))
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (dealt.fp.Ext ×
    dealt.gf.Big)) × (Slice (Array Std.U32 256#usize)))
  := do
  let r ← pingo.wire.Reader.new reply
  let (r1, r2, keys1) ← dealt.coordinator.add_keys r keys
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← pingo.names.RESPONSE
    let (r3, _) ← pingo.wire.Reader.take r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← 5#usize * 256#usize
      let r4 ← pingo.wire.unpack val 23#u32 i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref val1
        let (r5, z1) ← coordinator.add_response s z
        ok (r5, keys1, z1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r5, keys1, z)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r4, keys1, z)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, keys1, z)

/-- [glaze_helped::dealt::coordinator::add_replies]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.add_replies_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (keys : Slice (dealt.fp.Ext × dealt.gf.Big))
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (dealt.fp.Ext
    × dealt.gf.Big)) × (Slice (Array Std.U32 256#usize))) ((core.result.Result
    Unit pingo.Abort) × (Slice (dealt.fp.Ext × dealt.gf.Big)) × (Slice (Array
    Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), keys, z))
  | some p =>
    let v ← Slice.index_usize replies p
    let s := alloc.vec.Vec.deref v
    let (r, keys1, z1) ← dealt.coordinator.add_reply s keys z
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, keys1, z1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, keys1, z1))

/-- [glaze_helped::dealt::coordinator::add_replies]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.add_replies_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (keys : Slice (dealt.fp.Ext × dealt.gf.Big))
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (dealt.fp.Ext ×
    dealt.gf.Big)) × (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, keys1, z1) => dealt.coordinator.add_replies_loop.body replies
      iter1 keys1 z1)
    (iter, keys, z)

/-- [glaze_helped::dealt::coordinator::add_replies]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.add_replies
  (replies : Slice (alloc.vec.Vec Std.U8))
  (keys : Slice (dealt.fp.Ext × dealt.gf.Big))
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (dealt.fp.Ext ×
    dealt.gf.Big)) × (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len replies
  dealt.coordinator.add_replies_loop { start := 0#usize, «end» := i } replies
    keys z

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::new]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.new
  (group : alloc.sync.Arc key.Group) (layout : pingo.engine.Layout) :
  Result (core.result.Result (dealt.coordinator.Coordinator × (alloc.vec.Vec
    Std.U8)) pingo.Abort)
  := do
  let i ← pingo.params.MOST_ATTEMPTS
  let small : Bool ←
    if layout.blocks < i
    then do
         let i1 ← pingo.params.MOST_ATTEMPTS
         ok (layout.attempts < i1)
    else ok false
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
  let r ← rows.Plan.impl.row g.plan
  if r.dealt
  then
    if small
    then
      let i1 ← pingo.engine.Layout.count layout
      if i1 = 0#usize
      then ok (core.result.Result.Err pingo.Abort.Refused)
      else
        let i2 ← pingo.engine.Layout.count layout
        let i3 ← pingo.params.MOST_ATTEMPTS
        if i2 > i3
        then ok (core.result.Result.Err pingo.Abort.Refused)
        else
          let a := Array.repeat 64#usize 0#u8
          let zero := Array.repeat 64#usize 0#u8
          let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
          let request ← dealt.names.request g1 layout
          let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
          let steering ← key.dealt.steering g2
          ok (core.result.Result.Ok
            ({
               group,
               steering,
               layout,
               pid := zero,
               relay := none,
               coins := { masked := (alloc.vec.Vec.new Std.U16), digest := a },
               lst := zero,
               tr := zero,
               linked := zero
             }, request))
    else ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::t]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.t
  (self : dealt.coordinator.Coordinator) : Result Std.Usize := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  ok g.d.row.t

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::named]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.named
  (self : dealt.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.coordinator.Coordinator)
  := do
  let i ← dealt.coordinator.Coordinator.t self
  let r ← dealt.coordinator.lengths replies i 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let list ← dealt.coordinator.joined replies
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let v ← dealt.names.request g1 self.layout
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref list
    let a ← pingo.names.pool g.kid s s1
    ok (core.result.Result.Ok list, { self with pid := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::coins]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.impl.coins
  (self : dealt.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result dealt.coordinator.After pingo.Abort) ×
    dealt.coordinator.Coordinator)
  := do
  let (o, _) := core.option.Option.take self.relay
  let relay ←
    match o with
    | none =>
      do
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let i ← rows.Plan.impl.receivers g1.plan
      dealt.engine.Relay.new g.d i self.pid self.layout
    | some relay1 => ok relay1
  let (next, relay1) ← dealt.engine.Relay.impl.round relay replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch next
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | dealt.engine.Replies.Each messages =>
      ok (core.result.Result.Ok (dealt.coordinator.After.Coins messages),
        { self with relay := (some relay1) })
    | dealt.engine.Replies.Last messages coins =>
      ok (core.result.Result.Ok (dealt.coordinator.After.Roots messages),
        { self with relay := (some relay1), coins })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dealt.coordinator.After (core.convert.FromSame pingo.Abort) residual
    ok (r, { self with relay := (some relay1) })

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::rooted]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.rooted_loop.body
  (a : alloc.sync.Arc key.Group) (l : pingo.engine.Layout)
  (a1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (deals : alloc.vec.Vec dealt.deal.Deal) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.deal.Deal)) (alloc.vec.Vec dealt.deal.Deal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done deals)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let d ← dealt.names.pool_deal g a1 l p
    let deals1 ← alloc.vec.Vec.push deals d
    ok (cont (iter1, deals1))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::rooted]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.rooted_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (l : pingo.engine.Layout) (a1 : Array Std.U8 64#usize)
  (deals : alloc.vec.Vec dealt.deal.Deal) :
  Result (alloc.vec.Vec dealt.deal.Deal)
  := do
  loop
    (fun (iter1, deals1) => dealt.coordinator.Coordinator.rooted_loop.body a l
      a1 iter1 deals1)
    (iter, deals)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::rooted]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.rooted
  (self : dealt.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × dealt.coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.coins.masked
  let i1 ← pingo.engine.Layout.count self.layout
  if i != i1
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    let i2 ← dealt.coordinator.Coordinator.t self
    let deals := alloc.vec.Vec.with_capacity dealt.deal.Deal i2
    let i3 ← dealt.coordinator.Coordinator.t self
    let deals1 ←
      dealt.coordinator.Coordinator.rooted_loop
        { start := 0#usize, «end» := i3 } self.group self.layout self.pid deals
    let s := alloc.vec.Vec.deref deals1
    let i4 ← dealt.names.rooted_len self.layout
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let r ← dealt.coordinator.hand replies s i4 s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (common, out) := val
      let s2 := alloc.vec.Vec.deref common
      let a ← pingo.names.list self.pid s2
      ok (core.result.Result.Ok out, { self with lst := a })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
      ok (r1, self)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::tossed]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.tossed
  (self : dealt.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.coordinator.Coordinator)
  := do
  let i ← dealt.coordinator.Coordinator.t self
  let r ← dealt.coordinator.lengths replies i 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let list ← dealt.coordinator.joined replies
    let s := alloc.vec.Vec.deref list
    let a ← dealt.names.turn self.lst self.coins s
    ok (core.result.Result.Ok list, { self with tr := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::linked]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.impl.linked_loop.body
  (self : dealt.coordinator.Coordinator)
  (iter : core.ops.range.Range Std.Usize)
  (deals : alloc.vec.Vec dealt.deal.Deal) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.deal.Deal)) (dealt.coordinator.Coordinator × (alloc.vec.Vec
    dealt.deal.Deal)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, deals))
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let d ← dealt.names.link_deal g self.pid self.layout p
    let deals1 ← alloc.vec.Vec.push deals d
    ok (cont (iter1, deals1))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::linked]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.impl.linked_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : dealt.coordinator.Coordinator)
  (deals : alloc.vec.Vec dealt.deal.Deal) :
  Result (dealt.coordinator.Coordinator × (alloc.vec.Vec dealt.deal.Deal))
  := do
  loop
    (fun (iter1, deals1) => dealt.coordinator.Coordinator.impl.linked_loop.body
      self iter1 deals1)
    (iter, deals)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::linked]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.impl.linked
  (self : dealt.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × dealt.coordinator.Coordinator)
  := do
  let i ← dealt.coordinator.Coordinator.t self
  let deals := alloc.vec.Vec.with_capacity dealt.deal.Deal i
  let i1 ← dealt.coordinator.Coordinator.t self
  let (self1, deals1) ←
    dealt.coordinator.Coordinator.impl.linked_loop
      { start := 0#usize, «end» := i1 } self deals
  let s := alloc.vec.Vec.deref deals1
  let i2 ← dealt.names.linked_len self1.layout
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let r ← dealt.coordinator.hand replies s i2 s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (common, out) := val
    let s2 := alloc.vec.Vec.deref common
    let (a, _) ← dealt.names.linked self1.tr s2
    ok (core.result.Result.Ok out, { self1 with linked := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
    ok (r1, self1)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::commit]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.commit
  (self : dealt.coordinator.Coordinator) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← pingo.hash.number b
  let s ← lift (Array.to_slice a)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::committed]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.committed
  (self : dealt.coordinator.Coordinator) (b : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result dealt.coordinator.Committed pingo.Abort)
  := do
  if b >= self.layout.blocks
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let i := alloc.vec.Vec.len self.coins.masked
    let i1 ← pingo.engine.Layout.count self.layout
    if i != i1
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      let i2 ← pingo.names.CELLS
      let count ← self.layout.attempts * i2
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let r ← rows.Plan.impl.row g.plan
      let i3 ← dealt.coordinator.Coordinator.t self
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let i4 ← dealt.names.cells_len g1 self.layout
      let i5 ← 64#usize + i4
      let r1 ← dealt.coordinator.lengths replies i3 i5
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
        let (r2, cms, s1) ←
          dealt.coordinator.add_cells replies r.cell (alloc.vec.Vec.new Std.U8)
            s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let sum1 := deref_mut_back s1
          let s2 := alloc.vec.Vec.deref sum1
          let padded ← pingo.wire.pack s2 r.cell (alloc.vec.Vec.new Std.U8)
          ok (core.result.Result.Ok { pid := self.pid, b, cms, padded })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            dealt.coordinator.Committed (core.convert.FromSame pingo.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          dealt.coordinator.Committed (core.convert.FromSame pingo.Abort)
          residual

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::owns]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.owns
  (self : dealt.coordinator.Coordinator) (block : dealt.coordinator.Committed)
  :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 block.pid
      self.pid
  if b
  then
    if block.b < self.layout.blocks
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::reveal]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.reveal_loop.body
  (approvers : Std.U64) (mu : Array Std.U8 64#usize)
  (head : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let s := alloc.vec.Vec.deref head
    let i ← approvers >>> p
    let i1 ← lift (i &&& 1#u64)
    let v ← dealt.coordinator.told s (i1 = 1#u64) mu
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::reveal]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.reveal_loop
  (iter : core.ops.range.Range Std.Usize) (approvers : Std.U64)
  (mu : Array Std.U8 64#usize) (head : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => dealt.coordinator.Coordinator.reveal_loop.body
      approvers mu head iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::reveal]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.reveal
  (self : dealt.coordinator.Coordinator) (block : dealt.coordinator.Committed)
  (approvers : Std.U64) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (dealt.coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) pingo.Abort)
  := do
  let r ← dealt.coordinator.Coordinator.owns self block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← rows.Plan.all g1.plan
    let b ← rows.Plan.approving g.plan approvers i
    if b
    then
      let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let o ← mldsa.hash.mu g2.public.tr ctx msg
      let r1 ← core.option.Option.ok_or o pingo.Abort.Refused
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← pingo.hash.number block.b
        let s ← lift (Array.to_slice a)
        let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let i1 ← dealt.coordinator.Coordinator.t self
        let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i1
        let a1 ← lift (core.num.U64.to_le_bytes approvers)
        let s1 ← lift (Array.to_slice a1)
        let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head s1
        let s2 := alloc.vec.Vec.deref block.cms
        let head2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head1 s2
        let s3 := alloc.vec.Vec.deref block.padded
        let head3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head2 s3
        let i2 ← dealt.coordinator.Coordinator.t self
        let out1 ←
          dealt.coordinator.Coordinator.reveal_loop
            { start := 0#usize, «end» := i2 } approvers val head3 out
        let s4 := alloc.vec.Vec.deref block.padded
        let sum ← pingo.names.sum self.pid block.b s4
        let s5 := alloc.vec.Vec.deref block.cms
        let ct1 ← names.content self.linked block.b val approvers s5 sum
        let a2 := Array.repeat 64#usize 0#u8
        ok (core.result.Result.Ok
          ({
             block,
             mu := val,
             ct := ct1,
             sds := (alloc.vec.Vec.new (Array Std.U8 48#usize)),
             call := none,
             view := a2
           }, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (dealt.coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame pingo.Abort) residual
    else ok (core.result.Result.Err pingo.Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (dealt.coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::revealed]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.revealed_loop.body
  (v : alloc.vec.Vec (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        48#usize)) v p
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::revealed]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.revealed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 48#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.coordinator.Coordinator.revealed_loop.body v
      iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::revealed]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.revealed
  (self : dealt.coordinator.Coordinator) (s : dealt.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    dealt.coordinator.Session)
  := do
  let r ← dealt.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← dealt.coordinator.Coordinator.t self
    let r1 ← dealt.coordinator.lengths replies i pingo.names.SD
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← alloc.vec.Vec.clear Global s.sds
      let (r2, v1) ← dealt.coordinator.read_sds replies v
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← pingo.hash.number s.block.b
        let s1 ← lift (Array.to_slice a)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let i1 := alloc.vec.Vec.len v1
        let out1 ←
          dealt.coordinator.Coordinator.revealed_loop
            { start := 0#usize, «end» := i1 } v1 out
        ok (core.result.Result.Ok out1, { s with sds := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r3, { s with sds := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::pick]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.pick
  (self : dealt.coordinator.Coordinator) (b : Std.Usize)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (core.result.Result (Option glaze.steer.Pick) pingo.Abort)
  := do
  let r ← dealt.coordinator.scores_of replies k
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← b * self.layout.attempts
    let i1 ← i + k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        self.coins.masked i1
    let s := alloc.vec.Vec.deref val
    let b1 ← dealt.names.passes g i2 s
    if b1
    then
      let i3 ← 6#usize * k
      let i4 ← 6#usize * k
      let i5 ← i4 + 6#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.U16
          256#usize)) cells { start := i3, «end» := i5 }
      let i6 ← dealt.coordinator.Coordinator.t self
      let o ← glaze.steer.steer self.steering mu s1 i6
      ok (core.result.Result.Ok o)
    else ok (core.result.Result.Ok none)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option glaze.steer.Pick) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::first_pick]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.first_pick_loop.body
  (a : alloc.sync.Arc key.Group) (t : glaze.steer.Table) (i : Std.Usize)
  (i1 : Std.Usize) (a1 : Array Std.U8 64#usize) (o : Option dealt.engine.Relay)
  (c : pingo.engine.Coins) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize) (b : Std.Usize)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    (Option (Std.Usize × glaze.steer.Pick)) pingo.Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok none))
  | some k =>
    let r ←
      dealt.coordinator.Coordinator.pick
        {
          group := a,
          steering := t,
          layout := { blocks := i, attempts := i1 },
          pid := a1,
          relay := o,
          coins := c,
          lst := a2,
          tr := a3,
          linked := a4
        } b mu cells replies k
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none => ok (cont iter1)
      | some pick => ok (done (core.result.Result.Ok (some (k, pick))))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (Std.Usize × glaze.steer.Pick)) (core.convert.FromSame
          pingo.Abort) residual
      ok (done r1)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::first_pick]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.first_pick_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (t : glaze.steer.Table) (i : Std.Usize) (i1 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (o : Option dealt.engine.Relay)
  (c : pingo.engine.Coins) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize) (b : Std.Usize)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (Std.Usize × glaze.steer.Pick))
    pingo.Abort)
  := do
  loop
    (fun iter1 => dealt.coordinator.Coordinator.first_pick_loop.body a t i i1
      a1 o c a2 a3 a4 b mu cells replies iter1)
    iter

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::first_pick]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.coordinator.Coordinator.first_pick
  (self : dealt.coordinator.Coordinator) (b : Std.Usize)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result (core.result.Result (Option (Std.Usize × glaze.steer.Pick))
    pingo.Abort)
  := do
  dealt.coordinator.Coordinator.first_pick_loop
    { start := «from», «end» := self.layout.attempts } self.group self.steering
    self.layout.blocks self.layout.attempts self.pid self.relay self.coins
    self.lst self.tr self.linked b mu cells replies

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::scored]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.scored
  (self : dealt.coordinator.Coordinator) (s : dealt.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result ((core.result.Result (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
    pingo.Abort) × dealt.coordinator.Session)
  := do
  let r ← dealt.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← dealt.coordinator.Coordinator.t self
    let i1 ← 2#usize * self.layout.attempts
    let r1 ← dealt.coordinator.lengths replies i i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 := alloc.vec.Vec.len s.sds
      let i3 ← dealt.coordinator.Coordinator.t self
      if i2 != i3
      then ok (core.result.Result.Err pingo.Abort.Refused, s)
      else
        let s1 := alloc.vec.Vec.deref s.block.cms
        let s2 := alloc.vec.Vec.deref s.block.padded
        let s3 := alloc.vec.Vec.deref s.sds
        let r2 ← dealt.names.open g self.layout self.pid s.block.b s1 s2 s3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s4 := alloc.vec.Vec.deref val
          let r3 ←
            dealt.coordinator.Coordinator.first_pick self s.block.b s.mu s4
              replies «from»
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            match val1 with
            | none => ok (core.result.Result.Ok none, s)
            | some p =>
              let (k, pick) := p
              let a ← pingo.hash.number k
              let s5 ← lift (Array.to_slice a)
              let call ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
              let a1 ← pingo.hash.number s.block.b
              let s6 ← lift (Array.to_slice a1)
              let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
              let s7 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                  pick.c_tilde { «end» := pingo.names.HASH }
              let call1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 call s7
              let call2 ← dealt.coordinator.add_scores replies k call1
              let a2 ← pingo.hash.number k
              let s8 ← lift (Array.to_slice a2)
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
              let out2 ← dealt.coordinator.add_scores replies k out1
              ok (core.result.Result.Ok (some (k, out2)),
                { s with call := (some (pick, call2)) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
                (core.convert.FromSame pingo.Abort) residual
            ok (r4, s)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
              (core.convert.FromSame pingo.Abort) residual
          ok (r3, s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (Std.Usize × (alloc.vec.Vec Std.U8))) (core.convert.FromSame
          pingo.Abort) residual
      ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (Std.Usize × (alloc.vec.Vec Std.U8))) (core.convert.FromSame
        pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::proved]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.proved_loop.body
  (self : dealt.coordinator.Coordinator) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (deals : alloc.vec.Vec dealt.deal.Deal) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.deal.Deal)) (dealt.coordinator.Coordinator × (alloc.vec.Vec
    dealt.deal.Deal)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, deals))
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let d ← dealt.names.block_deal g self.pid b p
    let deals1 ← alloc.vec.Vec.push deals d
    ok (cont (iter1, deals1))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::proved]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.proved_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : dealt.coordinator.Coordinator) (b : Std.Usize)
  (deals : alloc.vec.Vec dealt.deal.Deal) :
  Result (dealt.coordinator.Coordinator × (alloc.vec.Vec dealt.deal.Deal))
  := do
  loop
    (fun (iter1, deals1) => dealt.coordinator.Coordinator.proved_loop.body self
      b iter1 deals1)
    (iter, deals)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::proved]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.proved
  (self : dealt.coordinator.Coordinator) (s : dealt.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × dealt.coordinator.Session)
  := do
  let r ← dealt.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match s.call with
    | none => ok (core.result.Result.Err pingo.Abort.Refused, s)
    | some p =>
      let (_, call) := p
      let i ← dealt.coordinator.Coordinator.t self
      let deals := alloc.vec.Vec.with_capacity dealt.deal.Deal i
      let i1 ← dealt.coordinator.Coordinator.t self
      let (self1, deals1) ←
        dealt.coordinator.Coordinator.proved_loop
          { start := 0#usize, «end» := i1 } self s.block.b deals
      let a ← pingo.hash.number s.block.b
      let s1 ← lift (Array.to_slice a)
      let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let s2 := alloc.vec.Vec.deref call
      let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head s2
      let s3 := alloc.vec.Vec.deref deals1
      let i2 ← dealt.names.proof_len self1.layout
      let s4 := alloc.vec.Vec.deref head1
      let r1 ← dealt.coordinator.hand replies s3 i2 s4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (common, out) := val
        let s5 := alloc.vec.Vec.deref call
        let s6 := alloc.vec.Vec.deref common
        let (a1, _) ← dealt.names.view s.ct s5 s6
        ok (core.result.Result.Ok out, { s with view := a1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
        ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::answered]: loop body 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.answered_loop0.body
  (a : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some m =>
    let (e, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (dealt.fp.Ext
        × dealt.gf.Big)) keys m
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (dealt.fp.Ext
        × dealt.gf.Big)) keys m
    let s ← dealt.names.lock a m e b
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let (_, s2) ← pingo.names.shift s false s1
    let z1 := deref_mut_back s2
    ok (cont (iter1, z1))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::answered]: loop 0:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.answered_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec (dealt.fp.Ext × dealt.gf.Big))
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => dealt.coordinator.Coordinator.answered_loop0.body a
      keys iter1 z1)
    (iter, z)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::answered]: loop body 2:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.answered_loop1_loop0.body
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) sum l
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) z l
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i1 + i3
    let i5 ← core.num.I64.rem_euclid i4 pingo.params.Q
    let i6 ← lift (IScalar.hcast .U32 i5)
    let i7 ← mldsa.ring.centre i6
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) sum l
    let i8 ← lift (IScalar.cast .I64 i7)
    let a3 ← Array.update a2 i i8
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::answered]: loop 2:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.answered_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) =>
      dealt.coordinator.Coordinator.answered_loop1_loop0.body z l iter1 sum1)
    (iter, sum)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::answered]: loop body 1:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.coordinator.Coordinator.answered_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let a2 ← mldsa.ring.multiply c a1
    let a3 ← mldsa.ring.sub_assign a a2
    let z1 := index_mut_back a3
    let sum1 ←
      dealt.coordinator.Coordinator.answered_loop1_loop0
        { start := 0#usize, «end» := 256#usize } z1 sum l
    ok (cont (iter1, z1, sum1))

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::answered]: loop 1:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.coordinator.Coordinator.answered_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, z1, sum1) => dealt.coordinator.Coordinator.answered_loop1.body
      v c iter1 z1 sum1)
    (iter, z, sum)

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Coordinator}::answered]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Coordinator.answered
  (self : dealt.coordinator.Coordinator) (s : dealt.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let r ← dealt.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    match s.call with
    | none => ok (core.result.Result.Err pingo.Abort.Refused)
    | some p =>
      let (pick, _) := p
      let i ← dealt.coordinator.Coordinator.t self
      let i1 ← dealt.names.answer_len g
      let r1 ← dealt.coordinator.lengths replies i i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let keepers ← g.d.row.f + 1#usize
        let keys ←
          alloc.vec.from_elem (BuiltinClone (dealt.fp.Ext × dealt.gf.Big))
            (dealt.fp.Ext.ZERO, dealt.gf.Big.ZERO) keepers
        let a := Array.repeat 256#usize 0#u32
        let z ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a 5#usize
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys)
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z)
        let (r2, s3, s4) ← dealt.coordinator.add_replies replies s1 s2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let z1 := deref_mut_back1 s4
          let keys1 := deref_mut_back s3
          let z2 ←
            dealt.coordinator.Coordinator.answered_loop0
              { start := 0#usize, «end» := keepers } s.view keys1 z1
          let s5 ← lift (Array.to_slice pick.c_tilde)
          let (c, _) ← pingo.names.challenge s5
          let sum ← glaze.steer.offset pingo.params.FORMAT pick
          let sum1 ←
            dealt.coordinator.Coordinator.answered_loop1
              { start := 0#usize, «end» := 5#usize } g.fraction z2 c sum
          let s6 ← lift (Array.to_slice pick.c_tilde)
          let s7 := alloc.vec.Vec.deref sum1
          let s8 := alloc.vec.Vec.deref pick.w1
          let o ← glaze.fips.Public.finish g.public s6 s7 s8
          ok (core.result.Result.Ok o)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
          residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_helped::dealt::coordinator::{glaze_helped::dealt::coordinator::Session}::view]:
    Source: 'glaze/helped/src/dealt/coordinator.rs' -/
def _root_.glaze_helped.dealt.coordinator.Session.impl.view
  (self : dealt.coordinator.Session) : Result (Array Std.U8 64#usize) := do
  ok self.view

end glaze_helped
