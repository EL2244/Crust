-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::end]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.Reader.end
  (self : letter.Reader) (b : Slice Std.U8) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let i := Slice.len b
  if self = i
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::take]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.Reader.take
  (self : letter.Reader) (b : Slice Std.U8) (len : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) seed_engine.Abort) ×
    letter.Reader)
  := do
  let i := Slice.len b
  if self > i
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i1 := Slice.len b
    let i2 ← i1 - self
    if len > i2
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      let i3 ← self + len
      let i4 ← self + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := self, «end» := i4 }
      ok (core.result.Result.Ok s, i3)

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::number]: loop body 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.letter.Reader.number_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← 8#usize * i
    let i4 ← i2 <<< i3
    let out1 ← lift (out ||| i4)
    ok (cont (iter1, out1))

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::number]: loop 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop]
def _root_.frazil_robust.letter.Reader.number_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8) (out : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => letter.Reader.number_loop.body x iter1 out1)
    (iter, out)

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::number]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.Reader.number
  (self : letter.Reader) (b : Slice Std.U8) (len : Std.Usize) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × letter.Reader)
  := do
  let (r, self1) ← letter.Reader.take self b len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out ←
      letter.Reader.number_loop { start := 0#usize, «end» := len } val 0#usize
    ok (core.result.Result.Ok out, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self1)

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::digest]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.Reader.digest
  (self : letter.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) seed_engine.Abort) ×
    letter.Reader)
  := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (r, self1) ← letter.Reader.take self b 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let out1 := to_slice_mut_back s1
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1)

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::rest]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.Reader.rest
  (self : letter.Reader) (b : Slice Std.U8) : Result (Slice Std.U8) := do
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice
    Std.U8) b { start := self }

/-- [frazil_robust::letter::{frazil_robust::letter::Reader}::part]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.Reader.part
  (self : letter.Reader) (b : Slice Std.U8) (more : Bool) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    letter.Reader)
  := do
  if more
  then
    let (r, self1) ← letter.Reader.number self b 3#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, self2) ← letter.Reader.take self1 b val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
        ok (core.result.Result.Ok v, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self1)
  else
    let i := Slice.len b
    let len ← i - self
    let (r, self1) ← letter.Reader.take self b len
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
      ok (core.result.Result.Ok v, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self1)

/-- [frazil_robust::letter::split]: loop body 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.letter.split_loop.body
  (bytes : Slice Std.U8) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : letter.Reader)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × letter.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool) (letter.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, out, good))
  | some i =>
    if good
    then
      let i1 ← i + 1#usize
      let (r1, r2) ← letter.Reader.part r bytes (i1 < count)
      match r1 with
      | core.result.Result.Ok part =>
        let out1 ← alloc.vec.Vec.push out part
        ok (cont (iter1, r2, out1, true))
      | core.result.Result.Err _ => ok (cont (iter1, r2, out, false))
    else ok (cont (iter1, r, out, false))

/-- [frazil_robust::letter::split]: loop 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop]
def _root_.frazil_robust.letter.split_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (count : Std.Usize) (r : letter.Reader)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (letter.Reader × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, r1, out1, good1) => letter.split_loop.body bytes count iter1
      r1 out1 good1)
    (iter, r, out, good)

/-- [frazil_robust::letter::split]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.split
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) count
  let (r, out1, good) ←
    letter.split_loop { start := 0#usize, «end» := count } bytes count 0#usize
      out true
  if good
  then
    let i := Slice.len bytes
    if r = i
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [frazil_robust::letter::SPEND]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.SPEND : Std.U8 := 7#u8

/-- [frazil_robust::letter::SEAL]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.SEAL : Std.U8 := 22#u8

/-- [frazil_robust::letter::seal]: loop body 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.letter.seal_loop.body
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i + 1#usize
    let i2 := Slice.len parts
    let (i3, _) ← Slice.index_usize parts i
    let i4 ← lift (UScalar.cast_fromBool .U8 (i1 < i2))
    let i5 ← i4 <<< 7#i32
    let i6 ← lift (i3 ||| i5)
    let out1 ← alloc.vec.Vec.push out i6
    let out2 ←
      if i1 < i2
      then
        do
        let (_, v) ← Slice.index_usize parts i
        let i7 := alloc.vec.Vec.len v
        let i8 ← lift (UScalar.cast .U32 i7)
        let a ← lift (core.num.U32.to_le_bytes i8)
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
            { «end» := 3#usize }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      else ok out1
    let (_, v) ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
    ok (cont (iter1, out3))

/-- [frazil_robust::letter::seal]: loop 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop]
def _root_.frazil_robust.letter.seal_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => letter.seal_loop.body parts iter1 out1)
    (iter, out)

/-- [frazil_robust::letter::seal]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.seal
  (parts : Slice (Std.U8 × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parts
  letter.seal_loop { start := 0#usize, «end» := i } parts (alloc.vec.Vec.new
    Std.U8)

/-- [frazil_robust::letter::MOST_PARTS]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.MOST_PARTS : Std.Usize := 256#usize

/-- [frazil_robust::letter::ABANDON]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.ABANDON : Std.U8 := 6#u8

/-- [frazil_robust::letter::answered]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.answered (kind : Std.U8) : Result Bool := do
  let b : Bool ←
    match kind with
    | 5#uscalar => ok true
    | 6#uscalar => ok true
    | 7#uscalar => ok true
    | 10#uscalar => ok true
    | 11#uscalar => ok true
    | 12#uscalar => ok true
    | _ => ok false
  ok (¬ b)

/-- [frazil_robust::letter::LIST]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.LIST : Std.U8 := 8#u8

/-- [frazil_robust::letter::DISMISS]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.DISMISS : Std.U8 := 12#u8

/-- [frazil_robust::letter::join]: loop body 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.letter.join_loop.body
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
    let i1 ← i + 1#usize
    let i2 := Slice.len parts
    let out1 ←
      if i1 < i2
      then
        do
        let v ← Slice.index_usize parts i
        let i3 := alloc.vec.Vec.len v
        let i4 ← lift (UScalar.cast .U32 i3)
        let a ← lift (core.num.U32.to_le_bytes i4)
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
            { «end» := 3#usize }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      else ok out
    let v ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    ok (cont (iter1, out2))

/-- [frazil_robust::letter::join]: loop 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop]
def _root_.frazil_robust.letter.join_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => letter.join_loop.body parts iter1 out1)
    (iter, out)

/-- [frazil_robust::letter::join]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.join
  (parts : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len parts
  letter.join_loop { start := 0#usize, «end» := i } parts (alloc.vec.Vec.new
    Std.U8)

/-- [frazil_robust::letter::PAIR]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.PAIR : Std.U8 := 17#u8

/-- [frazil_robust::letter::SKETCH]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.SKETCH : Std.U8 := 16#u8

/-- [frazil_robust::letter::ANSWER]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.ANSWER : Std.U8 := 19#u8

/-- [frazil_robust::letter::PLACES]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.PLACES : Std.U8 := 14#u8

/-- [frazil_robust::letter::NEXT]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.NEXT : Std.U8 := 9#u8

/-- [frazil_robust::letter::DISPUTE]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.DISPUTE : Std.U8 := 15#u8

/-- [frazil_robust::letter::SHOW]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.SHOW : Std.U8 := 10#u8

/-- [frazil_robust::letter::LANES]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.LANES : Std.U8 := 13#u8

/-- [frazil_robust::letter::ACCOUNT]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.ACCOUNT : Std.U8 := 18#u8

/-- [frazil_robust::letter::SALT]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.SALT : Std.U8 := 0#u8

/-- [frazil_robust::letter::JOIN]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.JOIN : Std.U8 := 1#u8

/-- [frazil_robust::letter::KEY]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.KEY : Std.U8 := 21#u8

/-- [frazil_robust::letter::QUESTION]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.QUESTION : Std.U8 := 20#u8

/-- [frazil_robust::letter::KEYS]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.KEYS : Std.U8 := 4#u8

/-- [frazil_robust::letter::SUMS]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.SUMS : Std.U8 := 3#u8

/-- [frazil_robust::letter::STEP]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.STEP : Std.U8 := 2#u8

/-- [frazil_robust::letter::TAKE]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.TAKE : Std.U8 := 5#u8

/-- [frazil_robust::letter::CLOSE]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.CLOSE : Std.U8 := 11#u8

/-- [frazil_robust::letter::MOST_ANSWERED]
    Source: 'frazil-robust/src/letter.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.letter.MOST_ANSWERED : Std.Usize := 2#usize

/-- [frazil_robust::letter::next]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.next
  (letter1 : Slice Std.U8) (r : letter.Reader) :
  Result ((core.result.Result (Std.U8 × (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × letter.Reader)
  := do
  let (r1, r2) ← letter.Reader.number r letter1 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let kind ← lift (UScalar.cast .U8 val)
    let i ← kind >>> 7#i32
    let (r3, r4) ← letter.Reader.part r2 letter1 (i = 1#u8)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (kind, val1), r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.U8 × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.U8 × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r3, r2)

/-- [frazil_robust::letter::open]: loop body 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.letter.open_loop.body
  (letter1 : Slice Std.U8) (r : letter.Reader)
  (out : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) (more : Bool)
  (asked : Std.Usize) (good : Bool) :
  Result (ControlFlow (letter.Reader × (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec
    Std.U8))) × Bool × Std.Usize × Bool) ((alloc.vec.Vec (Std.U8 ×
    (alloc.vec.Vec Std.U8))) × Bool))
  := do
  if more
  then
    let (r1, r2) ← letter.next letter1 r
    match r1 with
    | core.result.Result.Ok p =>
      let (kind, body) := p
      let i ← lift (kind &&& 127#u8)
      let out1 ← alloc.vec.Vec.push out (i, body)
      let i1 ← lift (kind &&& 127#u8)
      let b ← letter.answered i1
      let i2 ← lift (UScalar.cast_fromBool .Usize b)
      let asked1 ← asked + i2
      let i3 := alloc.vec.Vec.len out1
      let good1 : Bool ←
        if i3 <= letter.MOST_PARTS
        then ok (asked1 <= letter.MOST_ANSWERED)
        else ok false
      if good1
      then
        let i4 ← kind >>> 7#i32
        ok (cont (r2, out1, i4 = 1#u8, asked1, true))
      else ok (cont (r2, out1, false, asked1, false))
    | core.result.Result.Err _ => ok (cont (r2, out, false, asked, false))
  else ok (done (out, good))

/-- [frazil_robust::letter::open]: loop 0:
    Source: 'frazil-robust/src/letter.rs' -/
@[rust_loop]
def _root_.frazil_robust.letter.open_loop
  (letter1 : Slice Std.U8) (r : letter.Reader)
  (out : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) (more : Bool)
  (asked : Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) × Bool)
  := do
  loop
    (fun (r1, out1, more1, asked1, good1) => letter.open_loop.body letter1 r1
      out1 more1 asked1 good1)
    (r, out, more, asked, good)

/-- [frazil_robust::letter::open]:
    Source: 'frazil-robust/src/letter.rs' -/
def _root_.frazil_robust.letter.open
  (letter1 : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
    seed_engine.Abort)
  := do
  let (out, good) ←
    letter.open_loop letter1 0#usize (alloc.vec.Vec.new (Std.U8 ×
      (alloc.vec.Vec Std.U8))) true 0#usize true
  if good
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

end frazil_robust
