-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedSpectrum
import Rust.RimeEarned.Funs.Frame
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.Pick
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::samples::TRIES]
    Source: 'rime-earned/src/samples.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.samples.TRIES : Std.U32 := 8#u32

/-- [rime_earned::samples::PART]
    Source: 'rime-earned/src/samples.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.samples.PART : Std.U32 := 20#u32

/-- [rime_earned::samples::BATCH]
    Source: 'rime-earned/src/samples.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.samples.BATCH : Std.U64 := 64#u64

/-- [rime_earned::samples::scan]: loop body 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop_body]
def _root_.rime_earned.samples.scan_loop.body
  (b : Slice Std.U8) (last : Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len b
  if «at» < i
  then
    let i1 ← Slice.index_usize b «at»
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    if i2 > last
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [rime_earned::samples::scan]: loop 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop]
def _root_.rime_earned.samples.scan_loop
  (b : Slice Std.U8) («at» : Std.Usize) (last : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => samples.scan_loop.body b last at1)
    «at»

/-- [rime_earned::samples::scan]:
    Source: 'rime-earned/src/samples.rs' -/
@[reducible]
def _root_.rime_earned.samples.scan
  (b : Slice Std.U8) («at» : Std.Usize) (last : Std.Usize) :
  Result Std.Usize
  := do
  samples.scan_loop b «at» last

/-- [rime_earned::samples::terms]: loop body 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop_body]
def _root_.rime_earned.samples.terms_loop.body
  (b : Array Std.U8 136#usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I16 256#usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    256#usize) × Std.Usize) ((Array Std.I16 256#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, «at»))
  | some n =>
    let s ← lift (Array.to_slice b)
    let i ← 255#usize - count
    let i1 ← i + n
    let at1 ← samples.scan s «at» i1
    let c1 ←
      if at1 < 136#usize
      then
        do
        let i2 ← Array.index_usize b at1
        let x ← lift (core.convert.num.FromUsizeU8.from i2)
        let i3 ← 1#usize + x
        let i4 ← Array.index_usize c i3
        let i5 ← 256#usize - count
        let i6 ← i5 + n
        let c2 ← Array.update c i6 i4
        let i7 ← n / 8#usize
        let i8 ← Array.index_usize b i7
        let i9 ← n % 8#usize
        let i10 ← i8 >>> i9
        let i11 ← lift (i10 &&& 1#u8)
        let i12 ← lift (UScalar.hcast .I16 i11)
        let i13 ← 2#i16 * i12
        let i14 ← 1#i16 - i13
        let i15 ← 1#usize + x
        Array.update c2 i15 i14
      else ok c
    let at2 ← at1 + 1#usize
    ok (cont (iter1, c1, at2))

/-- [rime_earned::samples::terms]: loop 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop]
def _root_.rime_earned.samples.terms_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 136#usize)
  (count : Std.Usize) (c : Array Std.I16 256#usize) («at» : Std.Usize) :
  Result ((Array Std.I16 256#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, c1, at1) => samples.terms_loop.body b count iter1 c1 at1)
    (iter, c, «at»)

/-- [rime_earned::samples::terms]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.terms
  (b : Array Std.U8 136#usize) (count : Std.Usize) :
  Result (Option (Array Std.I16 256#usize))
  := do
  let c := Array.repeat 256#usize 0#i16
  let (c1, «at») ←
    samples.terms_loop { start := 0#usize, «end» := count } b count c 8#usize
  if «at» <= 136#usize
  then ok (some c1)
  else ok none

/-- [rime_earned::samples::read_set]: loop body 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop_body]
def _root_.rime_earned.samples.read_set_loop.body
  (b : Slice Std.U8) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (set : Slice Std.U8) (taken : Array Bool 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Slice
    Std.U8) × (Array Bool 256#usize)) (Std.Usize × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», set))
  | some n =>
    let i ← 256#usize - m
    let i1 ← i + n
    let at1 ← samples.scan b «at» i1
    let i2 := Slice.len b
    let (set1, taken1, iter2) ←
      if at1 < i2
      then
        do
        let i3 ← Slice.index_usize b at1
        let x ← lift (core.convert.num.FromUsizeU8.from i3)
        let b1 ← Array.index_usize taken x
        let added ← if b1
                    then ok i1
                    else ok x
        let a ← Array.update taken added true
        let i4 ← lift (UScalar.cast .U8 added)
        let s ← Slice.update set n i4
        ok (s, a, iter1)
      else ok (set, taken, iter1)
    let at2 ← at1 + 1#usize
    ok (cont (iter2, at2, set1, taken1))

/-- [rime_earned::samples::read_set]: loop 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop]
def _root_.rime_earned.samples.read_set_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (set : Slice Std.U8) (m : Std.Usize) (taken : Array Bool 256#usize) :
  Result (Std.Usize × (Slice Std.U8))
  := do
  loop
    (fun (iter1, at1, set1, taken1) => samples.read_set_loop.body b m iter1 at1
      set1 taken1)
    (iter, «at», set, taken)

/-- [rime_earned::samples::read_set]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.read_set
  (b : Slice Std.U8) («at» : Std.Usize) (set : Slice Std.U8) :
  Result (Std.Usize × (Slice Std.U8))
  := do
  let m := Slice.len set
  let taken := Array.repeat 256#usize false
  samples.read_set_loop { start := 0#usize, «end» := m } b «at» set m taken

/-- [rime_earned::samples::read_sets]: loop body 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop_body]
def _root_.rime_earned.samples.read_sets_loop0.body
  (blocks : Slice (Array Std.U8 136#usize))
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 408#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    408#usize)) (Array Std.U8 408#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some a =>
    let i ← 136#usize * a
    let i1 ← a + 1#usize
    let i2 ← 136#usize * i1
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) b
        { start := i, «end» := i2 }
    let a1 ← Slice.index_usize blocks a
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let b1 := index_mut_back s2
    ok (cont (iter1, b1))

/-- [rime_earned::samples::read_sets]: loop 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop]
def _root_.rime_earned.samples.read_sets_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) (b : Array Std.U8 408#usize) :
  Result (Array Std.U8 408#usize)
  := do
  loop
    (fun (iter1, b1) => samples.read_sets_loop0.body blocks iter1 b1)
    (iter, b)

/-- [rime_earned::samples::read_sets]: loop body 1:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop_body]
def _root_.rime_earned.samples.read_sets_loop1.body
  (row : params.Row) (b : Array Std.U8 408#usize)
  (iter : core.ops.range.Range Std.Usize) (sets : Array Std.U8 287#usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    287#usize) × Std.Usize) ((Array Std.U8 287#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sets, «at»))
  | some r =>
    let s ← lift (Array.to_slice b)
    let i ← row.m * r
    let i1 ← r + 1#usize
    let i2 ← row.m * i1
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) sets
        { start := i, «end» := i2 }
    let (at1, s2) ← samples.read_set s «at» s1
    let sets1 := index_mut_back s2
    ok (cont (iter1, sets1, at1))

/-- [rime_earned::samples::read_sets]: loop 1:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop]
def _root_.rime_earned.samples.read_sets_loop1
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (b : Array Std.U8 408#usize) (sets : Array Std.U8 287#usize)
  («at» : Std.Usize) :
  Result ((Array Std.U8 287#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, sets1, at1) => samples.read_sets_loop1.body row b iter1 sets1
      at1)
    (iter, sets, «at»)

/-- [rime_earned::samples::read_sets]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.read_sets
  (row : params.Row) (blocks : Slice (Array Std.U8 136#usize)) :
  Result (Option (Array Std.U8 287#usize))
  := do
  let b := Array.repeat 408#usize 0#u8
  let sets := Array.repeat 287#usize 0#u8
  let b1 ←
    samples.read_sets_loop0 { start := 0#usize, «end» := 3#usize } blocks b
  let i ← params.Row.scored row
  let (sets1, «at») ←
    samples.read_sets_loop1 row { start := 0#usize, «end» := i } b1 sets
      0#usize
  if «at» <= 408#usize
  then ok (some sets1)
  else ok none

/-- [rime_earned::samples::passing]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.passing
  (row : params.Row) (tables : capped.spectrum.Tables)
  (b : Array Std.U8 136#usize) :
  Result (Option (capped.spectrum.Sparse × (Array Std.I32 128#usize)))
  := do
  let i ← params.Row.terms row
  let o ← samples.terms b i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let c ← capped.spectrum.Sparse.of_signs val
    let auto ← capped.spectrum.Sparse.auto c
    let b1 ← pick.flat row auto
    if b1
    then
      let a ← capped.spectrum.Sparse.spectrum c tables
      let b2 ← pick.low row a
      if b2
      then ok (some (c, auto))
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (capped.spectrum.Sparse × (Array Std.I32 128#usize)) residual

/-- [rime_earned::samples::attempt]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.attempt
  (row : params.Row) (tables : capped.spectrum.Tables)
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize) (s : Std.U32)
  (r : Std.U32) :
  Result (Option (capped.spectrum.Sparse × (Array Std.I32 128#usize)))
  := do
  let a := Array.repeat 136#usize 0#u8
  let block := Array.repeat 1#usize a
  let i ← s <<< samples.TRIES
  let i1 ← i + r
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U8 136#usize)))
      block ()
  let s2 ← capped.hash.f key frame.AGAIN i1 label s1
  let block1 := index_mut_back s2
  let s3 ← lift (Array.to_slice block1)
  ct.open_slice (Array.Insts.CoreMarkerCopy 136#usize core.marker.CopyU8) s3
  let a1 ← Array.index_usize block1 0#usize
  samples.passing row tables a1

/-- [rime_earned::samples::sample]: loop body 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop_body]
def _root_.rime_earned.samples.sample_loop.body
  (row : params.Row) (tables : capped.spectrum.Tables)
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize) (s : Std.U32)
  (found : Option (capped.spectrum.Sparse × (Array Std.I32 128#usize)))
  (r : Std.U32) :
  Result (ControlFlow ((Option (capped.spectrum.Sparse × (Array Std.I32
    128#usize))) × Std.U32) (Option (capped.spectrum.Sparse × (Array Std.I32
    128#usize))))
  := do
  let b := core.option.Option.is_none found
  if b
  then
    let i ← 1#u32 <<< samples.TRIES
    if r < i
    then
      let found1 ← samples.attempt row tables key label s r
      let r1 ← r + 1#u32
      ok (cont (found1, r1))
    else ok (done found)
  else ok (done found)

/-- [rime_earned::samples::sample]: loop 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop]
def _root_.rime_earned.samples.sample_loop
  (row : params.Row) (tables : capped.spectrum.Tables)
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize) (s : Std.U32)
  (found : Option (capped.spectrum.Sparse × (Array Std.I32 128#usize)))
  (r : Std.U32) :
  Result (Option (capped.spectrum.Sparse × (Array Std.I32 128#usize)))
  := do
  loop
    (fun (found1, r1) => samples.sample_loop.body row tables key label s found1
      r1)
    (found, r)

/-- [rime_earned::samples::sample]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.sample
  (row : params.Row) (tables : capped.spectrum.Tables)
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize) (s : Std.U32)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (Option samples.Sample)
  := do
  let found ← samples.sample_loop row tables key label s none 0#u32
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch found
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (c, auto) := val
    let o ← samples.read_sets row blocks
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (some { c, auto, sets := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        samples.Sample residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      samples.Sample residual

/-- [rime_earned::samples::batch_len]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.batch_len (first : Std.U64) («to» : Std.U64) : Result Std.U64 := do
  let i ← first % samples.BATCH
  let room ← samples.BATCH - i
  let i1 ← «to» - first
  if i1 < room
  then «to» - first
  else ok room

/-- [rime_earned::samples::batch]: loop body 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop_body]
def _root_.rime_earned.samples.batch_loop.body
  (row : params.Row) (tables : capped.spectrum.Tables)
  (key : Array Std.U8 32#usize) (part : Array Std.U8 64#usize) (s : Std.U32)
  (blocks : alloc.vec.Vec (Array Std.U8 136#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec samples.Sample)
  (short : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    samples.Sample) × Std.U64) ((alloc.vec.Vec samples.Sample) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, short))
  | some a =>
    let i ← lift (UScalar.cast .U32 a)
    let i1 ← s + i
    let i2 ← 3#usize * a
    let i3 ← 3#usize * a
    let i4 ← i3 + 3#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 136#usize)) blocks { start := i2, «end» := i4 }
    let o1 ← samples.sample row tables key part i1 s1
    match o1 with
    | none => let short1 ← short + 1#u64
              ok (cont (iter1, out, short1))
    | some x =>
      let out1 ← alloc.vec.Vec.push out x
      ok (cont (iter1, out1, short))

/-- [rime_earned::samples::batch]: loop 0:
    Source: 'rime-earned/src/samples.rs' -/
@[rust_loop]
def _root_.rime_earned.samples.batch_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (tables : capped.spectrum.Tables) (key : Array Std.U8 32#usize)
  (part : Array Std.U8 64#usize) (s : Std.U32)
  (blocks : alloc.vec.Vec (Array Std.U8 136#usize))
  (out : alloc.vec.Vec samples.Sample) (short : Std.U64) :
  Result ((alloc.vec.Vec samples.Sample) × Std.U64)
  := do
  loop
    (fun (iter1, out1, short1) => samples.batch_loop.body row tables key part s
      blocks iter1 out1 short1)
    (iter, out, short)

/-- [rime_earned::samples::batch]:
    Source: 'rime-earned/src/samples.rs' -/
def _root_.rime_earned.samples.batch
  (row : params.Row) (tables : capped.spectrum.Tables)
  (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize)
  (first : Std.U64) (count : Std.Usize) :
  Result ((alloc.vec.Vec samples.Sample) × Std.U64)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 97#u8, 114#u8, 116#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice label)
  let f1 ← frame.Framed.part f s1
  let i ← first >>> samples.PART
  let a ← lift (core.num.U64.to_le_bytes i)
  let s2 ← lift (Array.to_slice a)
  let f2 ← frame.Framed.part f1 s2
  let part ← frame.Framed.public 64#usize f2
  let i1 ← 1#u64 <<< samples.PART
  let i2 ← first % i1
  let s3 ← lift (UScalar.cast .U32 i2)
  let a1 := Array.repeat 136#usize 0#u8
  let i3 ← 3#usize * count
  let blocks ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a1
      i3
  let i4 ← 3#u32 * s3
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
  let s5 ← capped.hash.f key frame.CHECK i4 part s4
  let blocks1 := deref_mut_back s5
  let s6 := alloc.vec.Vec.deref blocks1
  ct.open_slice (Array.Insts.CoreMarkerCopy 136#usize core.marker.CopyU8) s6
  let out := alloc.vec.Vec.with_capacity samples.Sample count
  samples.batch_loop { start := 0#usize, «end» := count } row tables key part
    s3 blocks1 out 0#u64

end rime_earned
