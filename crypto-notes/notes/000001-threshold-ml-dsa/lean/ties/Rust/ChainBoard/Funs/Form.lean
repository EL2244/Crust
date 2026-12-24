-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
import Rust.ChainBoard.Ext
import Rust.ChainBoard.Funs.AllocSrcAlloc
import Rust.ChainBoard.Funs.AllocSrcSync
import Rust.ChainBoard.Funs.Board
import Rust.ChainBoard.Funs.CoreSrcOpsRange
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : Ext]

/-- [chain_prepared::form::put_length]: loop body 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.form.put_length_loop.body
  (out : alloc.vec.Vec Std.U8) (rest : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) ((alloc.vec.Vec
    Std.U8) × Std.Usize))
  := do
  if rest >= 128#usize
  then
    let i ← lift (UScalar.cast .U8 rest)
    let i1 ← lift (i ||| 128#u8)
    let out1 ← alloc.vec.Vec.push out i1
    let rest1 ← rest >>> 7#i32
    ok (cont (out1, rest1))
  else ok (done (out, rest))

/-- [chain_prepared::form::put_length]: loop 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop]
def _root_.chain_prepared.form.put_length_loop
  (out : alloc.vec.Vec Std.U8) (rest : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize)
  := do
  loop
    (fun (out1, rest1) => form.put_length_loop.body out1 rest1)
    (out, rest)

/-- [chain_prepared::form::put_length]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_length
  (out : alloc.vec.Vec Std.U8) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (out1, rest) ← form.put_length_loop out len
  let i ← lift (UScalar.cast .U8 rest)
  alloc.vec.Vec.push out1 i

/-- [chain_prepared::form::put_string]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_string
  (out : alloc.vec.Vec Std.U8) (bytes1 : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len bytes1
  let out1 ← form.put_length out i
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 bytes1

/-- [chain_prepared::form::put_digest]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_digest
  (out : alloc.vec.Vec Std.U8) (digest : Option (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match digest with
  | none => alloc.vec.Vec.push out 0#u8
  | some digest1 =>
    let out1 ← alloc.vec.Vec.push out 1#u8
    let s ← lift (Array.to_slice digest1)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [chain_prepared::form::put_roots]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_roots
  (out : alloc.vec.Vec Std.U8) (roots : board.Roots) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← form.put_digest out roots.table
  let a ← lift (core.num.U32.to_be_bytes roots.size)
  let s ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  form.put_digest out2 roots.keys

/-- [chain_prepared::form::put_entry]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_entry
  (out : alloc.vec.Vec Std.U8) (entry : board.Entry) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← board.Entry.fields entry out
  let out2 ←
    match entry with
    | board.Entry.Post _ _ _ _ => ok out1
    | board.Entry.Heads _ _ _ _ _ => ok out1
    | board.Entry.Show _ _ _ _ _ => ok out1
    | board.Entry.Bundles _ _ _ _ => ok out1
    | board.Entry.Root _ cover _ =>
      do
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref cover
      form.put_string out1 s
  let b ← board.Entry.signature entry
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
  form.put_string out2 s

/-- [chain_prepared::form::put_seeds]: loop body 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.form.put_seeds_loop.body
  (seeds : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize seeds i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [chain_prepared::form::put_seeds]: loop 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop]
def _root_.chain_prepared.form.put_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (seeds : Slice (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => form.put_seeds_loop.body seeds iter1 out1)
    (iter, out)

/-- [chain_prepared::form::put_seeds]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_seeds
  (out : alloc.vec.Vec Std.U8) (seeds : Slice (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len seeds
  let out1 ← form.put_length out i
  let i1 := Slice.len seeds
  form.put_seeds_loop { start := 0#usize, «end» := i1 } out1 seeds

/-- [chain_prepared::form::put_entries]: loop body 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.form.put_entries_loop.body
  (entries : Slice board.Entry) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let e ← Slice.index_usize entries i
    let out1 ← form.put_entry out e
    ok (cont (iter1, out1))

/-- [chain_prepared::form::put_entries]: loop 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop]
def _root_.chain_prepared.form.put_entries_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (entries : Slice board.Entry) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => form.put_entries_loop.body entries iter1 out1)
    (iter, out)

/-- [chain_prepared::form::put_entries]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_entries
  (out : alloc.vec.Vec Std.U8) (entries : Slice board.Entry) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len entries
  let out1 ← form.put_length out i
  let i1 := Slice.len entries
  form.put_entries_loop { start := 0#usize, «end» := i1 } out1 entries

/-- [chain_prepared::form::put_place]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_place
  (out : alloc.vec.Vec Std.U8) («at» : board.Place) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out «at».post.step
  let a ← lift (core.num.U32.to_be_bytes «at».post.size)
  let s ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let s1 ← lift (Array.to_slice «at».post.digest)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  let a1 ← lift (core.num.U128.to_be_bytes «at».heads)
  let s2 ← lift (Array.to_slice a1)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
  let a2 ← lift (core.num.U128.to_be_bytes «at».owed)
  let s3 ← lift (Array.to_slice a2)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s3
  let out6 ←
    match «at».show with
    | none => alloc.vec.Vec.push out5 0#u8
    | some p =>
      do
      let (size, digest) := p
      let out7 ← alloc.vec.Vec.push out5 1#u8
      let a3 ← lift (core.num.U32.to_be_bytes size)
      let s4 ← lift (Array.to_slice a3)
      let out8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out7 s4
      let s5 ← lift (Array.to_slice digest)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out8 s5
  let a3 ← lift (core.num.U128.to_be_bytes «at».bundles)
  let s4 ← lift (Array.to_slice a3)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s4

/-- [chain_prepared::form::put_places]: loop body 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.form.put_places_loop.body
  (steps : Slice Std.U8) (posts1 : Slice (Option board.Place))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize steps i
    let out1 ← alloc.vec.Vec.push out i1
    let o1 ← Slice.index_usize posts1 i
    match o1 with
    | none => let out2 ← alloc.vec.Vec.push out1 0#u8
              ok (cont (iter1, out2))
    | some «at» =>
      let out2 ← alloc.vec.Vec.push out1 1#u8
      let out3 ← form.put_place out2 «at»
      ok (cont (iter1, out3))

/-- [chain_prepared::form::put_places]: loop 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop]
def _root_.chain_prepared.form.put_places_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (steps : Slice Std.U8) (posts1 : Slice (Option board.Place)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => form.put_places_loop.body steps posts1 iter1 out1)
    (iter, out)

/-- [chain_prepared::form::put_places]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_places
  (out : alloc.vec.Vec Std.U8) (steps : Slice Std.U8)
  (posts1 : Slice (Option board.Place)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len posts1
  form.put_places_loop { start := 0#usize, «end» := i } out steps posts1

/-- [chain_prepared::form::put_session]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.put_session
  (out : alloc.vec.Vec Std.U8) (session : board.Session) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U16.to_be_bytes session.round)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a1 ← lift (core.num.U16.to_be_bytes session.named)
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i := read_discriminant session.stage
  let i1 ← lift (IScalar.hcast .U8 i)
  let out3 ← alloc.vec.Vec.push out2 i1
  let a2 ← lift (core.num.U64.to_be_bytes session.since)
  let s2 ← lift (Array.to_slice a2)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
  let a3 ← lift (core.num.U128.to_be_bytes session.participants)
  let s3 ← lift (Array.to_slice a3)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s3
  let a4 ← lift (core.num.U128.to_be_bytes session.readers)
  let s4 ← lift (Array.to_slice a4)
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s4
  let out7 ← form.put_roots out6 session.roots
  let s5 := alloc.vec.Vec.deref session.steps
  let s6 := alloc.vec.Vec.deref session.posts
  form.put_places out7 s5 s6

/-- [chain_prepared::form::left]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.left
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (len : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len bytes1
  let i1 ← i - «at»
  ok (i1 >= len)

/-- [chain_prepared::form::fixed]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.fixed
  (N : Std.Usize) (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + N
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes1 { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [chain_prepared::form::length]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.length
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let b ← form.left bytes1 «at» 1#usize
  if b
  then
    let i ← Slice.index_usize bytes1 «at»
    let first ← lift (core.convert.num.FromUsizeU8.from i)
    if first < 128#usize
    then let i1 ← «at» + 1#usize
         ok (some (first, i1))
    else
      let b1 ← form.left bytes1 «at» 2#usize
      if b1
      then
        let i1 ← «at» + 1#usize
        let i2 ← Slice.index_usize bytes1 i1
        if i2 = 0#u8
        then ok none
        else
          let i3 ← «at» + 1#usize
          let i4 ← Slice.index_usize bytes1 i3
          let second ← lift (core.convert.num.FromUsizeU8.from i4)
          if second < 128#usize
          then
            let i5 ← first - 128#usize
            let i6 ← 128#usize * second
            let i7 ← i5 + i6
            let i8 ← «at» + 2#usize
            ok (some (i7, i8))
          else
            let b2 ← form.left bytes1 «at» 3#usize
            if b2
            then
              let i5 ← «at» + 2#usize
              let i6 ← Slice.index_usize bytes1 i5
              if i6 = 0#u8
              then ok none
              else
                let i7 ← «at» + 2#usize
                let i8 ← Slice.index_usize bytes1 i7
                if i8 >= 128#u8
                then ok none
                else
                  let i9 ← first - 128#usize
                  let i10 ← second - 128#usize
                  let i11 ← 128#usize * i10
                  let i12 ← i9 + i11
                  let i13 ← «at» + 2#usize
                  let i14 ← Slice.index_usize bytes1 i13
                  let i15 ← lift (core.convert.num.FromUsizeU8.from i14)
                  let i16 ← 16384#usize * i15
                  let i17 ← i12 + i16
                  let i18 ← «at» + 3#usize
                  ok (some (i17, i18))
            else ok none
      else ok none
  else ok none

/-- [chain_prepared::form::string]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.string
  (bytes1 : bytes.bytes.Bytes) («at» : Std.Usize) (least : Std.Usize)
  (most : Std.Usize) :
  Result (Option (bytes.bytes.Bytes × Std.Usize))
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
  let o ← form.length s «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (len, «from») := val
    if len < least
    then ok none
    else
      if len > most
      then ok none
      else
        let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
        let b ← form.left s1 «from» len
        if b
        then
          let i ← «from» + len
          let b1 ←
            bytes.bytes.Bytes.slice
              (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize)
              bytes1 { start := «from», «end» := i }
          let i1 ← «from» + len
          ok (some (b1, i1))
        else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (bytes.bytes.Bytes × Std.Usize) residual

/-- [chain_prepared::form::flag]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.flag
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (len : Std.Usize) :
  Result (Option Bool)
  := do
  let b ← form.left bytes1 «at» 1#usize
  if b
  then
    let i ← Slice.index_usize bytes1 «at»
    if i > 1#u8
    then ok none
    else
      let i1 ← Slice.index_usize bytes1 «at»
      if i1 = 1#u8
      then
        let i2 ← «at» + 1#usize
        let b1 ← form.left bytes1 i2 len
        if b1
        then let i3 ← Slice.index_usize bytes1 «at»
             ok (some (i3 = 1#u8))
        else ok none
      else let i2 ← Slice.index_usize bytes1 «at»
           ok (some (i2 = 1#u8))
  else ok none

/-- [chain_prepared::form::digest]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.digest
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Option ((Option (Array Std.U8 48#usize)) × Std.Usize))
  := do
  let o ← form.flag bytes1 «at» varve.wire.DIGEST
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let i ← «at» + 1#usize
      let a ← varve.wire.digest_at bytes1 i
      let i1 ← «at» + 1#usize
      let i2 ← i1 + varve.wire.DIGEST
      ok (some (some a, i2))
    else let i ← «at» + 1#usize
         ok (some (none, i))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Option (Array Std.U8 48#usize)) × Std.Usize) residual

/-- [chain_prepared::form::roots]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.roots
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (board.Roots × Std.Usize))
  := do
  let o ← form.digest bytes1 «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (table, at1) := val
    let b ← form.left bytes1 at1 4#usize
    if b
    then
      let i ← at1 + 4#usize
      let o1 ← form.digest bytes1 i
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (keys, «end») := val1
        let a ← form.fixed 4#usize bytes1 at1
        let i1 ← lift (core.num.U32.from_be_bytes a)
        ok (some ({ table, size := i1, keys }, «end»))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (board.Roots × Std.Usize) residual
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (board.Roots × Std.Usize) residual

/-- [chain_prepared::form::post]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.post
  (bytes1 : Slice Std.U8) («at» : Std.Usize) : Result board.Post := do
  let i ← Slice.index_usize bytes1 «at»
  let i1 ← «at» + 1#usize
  let a ← form.fixed 4#usize bytes1 i1
  let i2 ← lift (core.num.U32.from_be_bytes a)
  let i3 ← «at» + 5#usize
  let a1 ← varve.wire.digest_at bytes1 i3
  ok { step := i, size := i2, digest := a1 }

/-- [chain_prepared::form::set]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.set (bytes1 : Slice Std.U8) («at» : Std.Usize) : Result Std.U128 := do
  let a ← form.fixed 16#usize bytes1 «at»
  ok (core.num.U128.from_le_bytes a)

/-- [chain_prepared::form::root]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.root
  (bytes1 : bytes.bytes.Bytes) («at» : Std.Usize) :
  Result (Option (board.Entry × Std.Usize))
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
  let i ← 1#usize + varve.wire.DIGEST
  let b ← form.left s «at» i
  if b
  then
    let i1 ← «at» + 1#usize
    let i2 ← i1 + varve.wire.DIGEST
    let i3 ← board.COVER
    let o ← form.string bytes1 i2 0#usize i3
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (cover, next) := val
      let i4 ← board.max_entry varve.setup.MAX_PARTIES
      let o1 ← form.string bytes1 next 0#usize i4
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (proof, «end») := val1
        let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
        let i5 ← «at» + 1#usize
        let a ← varve.wire.digest_at s1 i5
        ok (some (board.Entry.Root a cover proof, «end»))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (board.Entry × Std.Usize) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (board.Entry × Std.Usize) residual
  else ok none

/-- [chain_prepared::form::fields]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.fields (kind : Std.U8) : Result Std.Usize := do
  match kind with
  | 0#uscalar => 10#usize + varve.wire.DIGEST
  | 1#uscalar => ok 37#usize
  | 2#uscalar => 9#usize + varve.wire.DIGEST
  | _ => ok 21#usize

/-- [chain_prepared::form::signed]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.signed
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (signature : bytes.bytes.Bytes) :
  Result board.Entry
  := do
  let i ← «at» + 1#usize
  let a ← form.fixed 2#usize bytes1 i
  let round ← lift (core.num.U16.from_be_bytes a)
  let i1 ← «at» + 3#usize
  let a1 ← form.fixed 2#usize bytes1 i1
  let j ← lift (core.num.U16.from_be_bytes a1)
  let i2 ← Slice.index_usize bytes1 «at»
  match i2 with
  | 0#uscalar =>
    let i3 ← «at» + 5#usize
    let p ← form.post bytes1 i3
    ok (board.Entry.Post round j p signature)
  | 1#uscalar =>
    let i3 ← «at» + 5#usize
    let i4 ← form.set bytes1 i3
    let i5 ← «at» + 21#usize
    let i6 ← form.set bytes1 i5
    ok (board.Entry.Heads round j i4 i6 signature)
  | 2#uscalar =>
    let i3 ← «at» + 5#usize
    let a2 ← form.fixed 4#usize bytes1 i3
    let size ← lift (core.num.U32.from_be_bytes a2)
    let i4 ← «at» + 9#usize
    let a3 ← varve.wire.digest_at bytes1 i4
    ok (board.Entry.Show round j size a3 signature)
  | _ =>
    let i3 ← «at» + 5#usize
    let i4 ← form.set bytes1 i3
    ok (board.Entry.Bundles round j i4 signature)

/-- [chain_prepared::form::entry]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.entry
  (bytes1 : bytes.bytes.Bytes) («at» : Std.Usize) :
  Result (Option (board.Entry × Std.Usize))
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
  let b ← form.left s «at» 1#usize
  if b
  then
    let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
    let i ← Slice.index_usize s1 «at»
    if i > 4#u8
    then ok none
    else
      let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
      let i1 ← Slice.index_usize s2 «at»
      if i1 = 4#u8
      then form.root bytes1 «at»
      else
        let s3 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
        let i2 ← Slice.index_usize s3 «at»
        let fields1 ← form.fields i2
        let s4 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
        let b1 ← form.left s4 «at» fields1
        if b1
        then
          let i3 ← «at» + fields1
          let o ←
            form.string bytes1 i3 varve.wire.SIGNATURE varve.wire.SIGNATURE
          let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (signature, «end») := val
            let s5 ←
              bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
            let e ← form.signed s5 «at» signature
            ok (some (e, «end»))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (board.Entry × Std.Usize) residual
        else ok none
  else ok none

/-- [chain_prepared::form::seeds]: loop body 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.form.seeds_loop.body
  (bytes1 : Slice Std.U8) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← «from» + i1
    let a ← varve.wire.key_at bytes1 i2
    let seeds1 ← alloc.vec.Vec.push seeds a
    ok (cont (iter1, seeds1))

/-- [chain_prepared::form::seeds]: loop 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop]
def _root_.chain_prepared.form.seeds_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («from» : Std.Usize) (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seeds1) => form.seeds_loop.body bytes1 «from» iter1 seeds1)
    (iter, seeds)

/-- [chain_prepared::form::seeds]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.seeds
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Option ((alloc.vec.Vec (Array Std.U8 32#usize)) × Std.Usize))
  := do
  let o ← form.length bytes1 «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (count, «from») := val
    let i ← lift (UScalar.cast .Usize board.SKIPPED)
    let i1 ← i + 1#usize
    if count > i1
    then ok none
    else
      let i2 ← 32#usize * count
      let b ← form.left bytes1 «from» i2
      if b
      then
        let seeds ←
          form.seeds_loop { start := 0#usize, «end» := count } bytes1 «from»
            (alloc.vec.Vec.new (Array Std.U8 32#usize))
        let i3 ← 32#usize * count
        let i4 ← «from» + i3
        ok (some (seeds, i4))
      else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec (Array Std.U8 32#usize)) × Std.Usize) residual

/-- [chain_prepared::form::entries]: loop body 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.form.entries_loop.body
  (bytes1 : bytes.bytes.Bytes) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (entries : alloc.vec.Vec board.Entry) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec board.Entry) × Bool) ((alloc.vec.Vec board.Entry) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entries, valid))
  | some _ =>
    if valid
    then
      let o1 ← form.entry bytes1 «at»
      match o1 with
      | none => ok (cont (iter1, «at», entries, false))
      | some p =>
        let (entry, «end») := p
        let entries1 ← alloc.vec.Vec.push entries entry
        ok (cont (iter1, «end», entries1, true))
    else ok (cont (iter1, «at», entries, false))

/-- [chain_prepared::form::entries]: loop 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop]
def _root_.chain_prepared.form.entries_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : bytes.bytes.Bytes)
  («at» : Std.Usize) (entries : alloc.vec.Vec board.Entry) (valid : Bool) :
  Result ((alloc.vec.Vec board.Entry) × Bool)
  := do
  loop
    (fun (iter1, at1, entries1, valid1) => form.entries_loop.body bytes1 iter1
      at1 entries1 valid1)
    (iter, «at», entries, valid)

/-- [chain_prepared::form::entries]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.entries
  (bytes1 : bytes.bytes.Bytes) («at» : Std.Usize) :
  Result (Option (alloc.vec.Vec board.Entry))
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
  let o ← form.length s «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (count, at1) := val
    if count > board.ENTRIES
    then ok none
    else
      let (entries, valid) ←
        form.entries_loop { start := 0#usize, «end» := count } bytes1 at1
          (alloc.vec.Vec.new board.Entry) true
      if valid
      then ok (some entries)
      else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec board.Entry) residual

/-- [chain_prepared::form::wide]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.wide
  (bytes1 : Slice Std.U8) («at» : Std.Usize) : Result Std.U128 := do
  let a ← form.fixed 16#usize bytes1 «at»
  ok (core.num.U128.from_be_bytes a)

/-- [chain_prepared::form::place]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.place
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (board.Place × Std.Usize))
  := do
  let i ← «at» + 5#usize
  let i1 ← i + varve.wire.DIGEST
  let shown ← i1 + 32#usize
  let i2 ← 5#usize + varve.wire.DIGEST
  let i3 ← i2 + 32#usize
  let b ← form.left bytes1 «at» i3
  if b
  then
    let i4 ← 4#usize + varve.wire.DIGEST
    let o ← form.flag bytes1 shown i4
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let («show», next) ←
        if val
        then
          do
          let i5 ← shown + 1#usize
          let a ← form.fixed 4#usize bytes1 i5
          let size ← lift (core.num.U32.from_be_bytes a)
          let i6 ← shown + 5#usize
          let a1 ← varve.wire.digest_at bytes1 i6
          let i7 ← shown + 5#usize
          let i8 ← i7 + varve.wire.DIGEST
          ok (some (size, a1), i8)
        else do
             let i5 ← shown + 1#usize
             ok (none, i5)
      let b1 ← form.left bytes1 next 16#usize
      if b1
      then
        let i5 ← shown - 32#usize
        let heads ← form.wide bytes1 i5
        let i6 ← shown - 16#usize
        let owed ← form.wide bytes1 i6
        let p ← form.post bytes1 «at»
        let i7 ← form.wide bytes1 next
        let i8 ← next + 16#usize
        ok (some ({ post := p, heads, owed, «show», bundles := i7 }, i8))
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (board.Place × Std.Usize) residual
  else ok none

/-- [chain_prepared::form::party]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.party
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (Std.U8 × (Option board.Place) × Std.Usize))
  := do
  let b ← form.left bytes1 «at» 1#usize
  if b
  then
    let i ← «at» + 1#usize
    let o ← form.flag bytes1 i 0#usize
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if val
      then
        let i1 ← «at» + 2#usize
        let o1 ← form.place bytes1 i1
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (place, «end») := val1
          let i2 ← Slice.index_usize bytes1 «at»
          ok (some (i2, some place, «end»))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (Std.U8 × (Option board.Place) × Std.Usize) residual
      else
        let i1 ← Slice.index_usize bytes1 «at»
        let i2 ← «at» + 2#usize
        ok (some (i1, none, i2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.U8 × (Option board.Place) × Std.Usize) residual
  else ok none

/-- [chain_prepared::form::parties]: loop body 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.form.parties_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (steps : alloc.vec.Vec Std.U8) (posts1 : alloc.vec.Vec (Option board.Place))
  («at» : Std.Usize) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Option board.Place)) × Std.Usize × Bool)
    ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Option board.Place)) × Std.Usize
    × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (steps, posts1, «at», valid))
  | some _ =>
    if valid
    then
      let o1 ← form.party bytes1 «at»
      match o1 with
      | none => ok (cont (iter1, steps, posts1, «at», false))
      | some t =>
        let (step, post, «end») := t
        let steps1 ← alloc.vec.Vec.push steps step
        let posts2 ← alloc.vec.Vec.push posts1 post
        ok (cont (iter1, steps1, posts2, «end», true))
    else ok (cont (iter1, steps, posts1, «at», false))

/-- [chain_prepared::form::parties]: loop 0:
    Source: 'prepared/src/form.rs' -/
@[rust_loop]
def _root_.chain_prepared.form.parties_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (steps : alloc.vec.Vec Std.U8) (posts1 : alloc.vec.Vec (Option board.Place))
  («at» : Std.Usize) (valid : Bool) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Option board.Place)) ×
    Std.Usize × Bool)
  := do
  loop
    (fun (iter1, steps1, posts2, at1, valid1) => form.parties_loop.body bytes1
      iter1 steps1 posts2 at1 valid1)
    (iter, steps, posts1, «at», valid)

/-- [chain_prepared::form::parties]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.parties
  (bytes1 : Slice Std.U8) («from» : Std.Usize) (n : Std.Usize) :
  Result (Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Option
    board.Place))))
  := do
  let (steps, posts1, «at», valid) ←
    form.parties_loop { start := 0#usize, «end» := n } bytes1
      (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new (Option board.Place))
      «from» true
  if valid
  then
    let i := Slice.len bytes1
    if «at» = i
    then ok (some (steps, posts1))
    else ok none
  else ok none

/-- [chain_prepared::form::stage]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.stage (number : Std.U8) : Result (Option board.Stage) := do
  match number with
  | 0#uscalar => ok (some board.Stage.Posts)
  | 1#uscalar => ok (some board.Stage.Heads)
  | 2#uscalar => ok (some board.Stage.Shows)
  | 3#uscalar => ok (some board.Stage.Bundles)
  | _ => ok none

/-- [chain_prepared::form::session]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.session
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (setup : alloc.sync.Arc varve.setup.Setup) :
  Result (Option board.Session)
  := do
  let b ← form.left bytes1 «at» 45#usize
  if b
  then
    let i ← «at» + 4#usize
    let i1 ← Slice.index_usize bytes1 i
    let o ← form.stage i1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 ← «at» + 45#usize
      let o1 ← form.roots bytes1 i2
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (roots, next) := val1
        let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global setup
        let o2 ← form.parties bytes1 next s.n
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (steps, posts1) := val2
          let a ←
            alloc.sync.Arc.Insts.CoreCloneClone.clone
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone setup
          let a1 ← form.fixed 2#usize bytes1 «at»
          let i3 ← lift (core.num.U16.from_be_bytes a1)
          let i4 ← «at» + 5#usize
          let a2 ← form.fixed 8#usize bytes1 i4
          let i5 ← lift (core.num.U64.from_be_bytes a2)
          let i6 ← «at» + 13#usize
          let i7 ← form.wide bytes1 i6
          let i8 ← «at» + 29#usize
          let i9 ← form.wide bytes1 i8
          let i10 ← «at» + 2#usize
          let a3 ← form.fixed 2#usize bytes1 i10
          let i11 ← lift (core.num.U16.from_be_bytes a3)
          ok (some
            {
              setup := a,
              round := i3,
              stage := val,
              since := i5,
              participants := i7,
              steps,
              posts := posts1,
              readers := i9,
              named := i11,
              roots,
              closed := none
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            board.Session residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          board.Session residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        board.Session residual
  else ok none

/-- [chain_prepared::form::{chain_prepared::board::Entry}::to_bytes]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.Entry.to_bytes
  (self : board.Entry) : Result (alloc.vec.Vec Std.U8) := do
  form.put_entry (alloc.vec.Vec.new Std.U8) self

/-- [chain_prepared::form::{chain_prepared::board::Entry}::from_bytes]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.Entry.from_bytes
  (bytes1 : bytes.bytes.Bytes) : Result (Option board.Entry) := do
  let o ← form.entry bytes1 0#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (entry, «end») := val
    let i ← bytes.bytes.Bytes.len bytes1
    if «end» = i
    then ok (some entry)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      board.Entry residual

/-- [chain_prepared::form::{chain_prepared::board::Record}::to_bytes]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.Record.to_bytes
  (self : board.Record) : Result (alloc.vec.Vec Std.U8) := do
  let a ← lift (core.num.U64.to_be_bytes self.view)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a1 ← lift (core.num.U64.to_be_bytes self.parent)
  let s1 ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 := alloc.vec.Vec.deref self.seeds
  let out2 ← form.put_seeds out1 s2
  let out3 ← form.put_roots out2 self.next
  let s3 := alloc.vec.Vec.deref self.entries
  form.put_entries out3 s3

/-- [chain_prepared::form::{chain_prepared::board::Record}::from_head]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.Record.from_head
  (bytes1 : bytes.bytes.Bytes) : Result (Option board.Record) := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
  let b ← form.left s 0#usize 16#usize
  if b
  then
    let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
    let a ← form.fixed 8#usize s1 0#usize
    let view ← lift (core.num.U64.from_be_bytes a)
    let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
    let a1 ← form.fixed 8#usize s2 8#usize
    let parent ← lift (core.num.U64.from_be_bytes a1)
    if parent = core.num.U64.MAX
    then ok none
    else
      let s3 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
      let o ← form.seeds s3 16#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (seeds, «at») := val
        let s4 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
        let o1 ← form.roots s4 «at»
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (next, at1) := val1
          let o2 ← form.entries bytes1 at1
          let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            ok (some { view, parent, seeds, next, entries := val2 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              board.Record residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            board.Record residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          board.Record residual
  else ok none

/-- [chain_prepared::form::{chain_prepared::board::Board}::to_bytes]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.Board.to_bytes
  (self : board.Board) : Result (alloc.vec.Vec Std.U8) := do
  let out ← form.put_roots (alloc.vec.Vec.new Std.U8) self.running
  match self.session with
  | none => ok out
  | some session => form.put_session out session

/-- [chain_prepared::form::{chain_prepared::board::Board}::from_bytes]:
    Source: 'prepared/src/form.rs' -/
def _root_.chain_prepared.form.Board.from_bytes
  (bytes1 : Slice Std.U8) (setup : Option (alloc.sync.Arc varve.setup.Setup)) :
  Result (Option board.Board)
  := do
  let o ← form.roots bytes1 0#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (running, «at») := val
    match setup with
    | none => ok (some { running, session := none })
    | some setup1 =>
      let i := Slice.len bytes1
      if «at» < i
      then
        let o1 ← form.session bytes1 «at» setup1
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (some { running, session := (some val1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            board.Board residual
      else ok (some { running, session := none })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      board.Board residual

end chain_prepared
