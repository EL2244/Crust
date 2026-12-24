-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Halves
import Rust.Ogive.Funs.Keeper
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Nonce
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Pool
import Rust.Ogive.Funs.Score
import Rust.Ogive.Funs.Signer
import Rust.Ogive.Funs.Switch
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::block::put_head]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.put_head
  (pool1 : Array Std.U8 16#usize) (first : Std.U16) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice pool1)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← lift (core.num.U16.to_le_bytes first)
  let s1 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i ← lift (UScalar.cast .U8 count)
  alloc.vec.Vec.push out1 i

/-- [ogive::block::read_head]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.read_head
  (r : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result ((Array Std.U8 16#usize) × Std.U16 × Std.Usize)
    Abort) × pack.Reader)
  := do
  let (r1, r2) ← pack.Reader.array 16#usize r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.word r2 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pack.Reader.byte r4 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i ← lift (core.convert.num.FromUsizeU8.from val2)
        ok (core.result.Result.Ok (val, val1, i), r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U8 16#usize) × Std.U16 × Std.Usize)
            (core.convert.FromSame Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 16#usize) × Std.U16 × Std.Usize)
          (core.convert.FromSame Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 16#usize) × Std.U16 × Std.Usize) (core.convert.FromSame
        Abort) residual
    ok (r3, r2)

/-- [ogive::block::commitment]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.commitment
  (g : group.Group) (pid : Array Std.U8 64#usize) (first : Std.U16)
  (count : Std.Usize) (l : Std.U16) (sd : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (Option (wipe.Wiped (alloc.vec.Vec
    Std.U16))))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
  let f ← frame.h g.terms.form s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice pid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 first
  let i ← lift (UScalar.cast .U16 count)
  let x ← frame.Framed.word f3 i
  let f4 ← frame.Framed.word x l
  let f5 ← frame.Framed.part f4 sd
  let stream ← frame.Framed.open f5
  let cm := Array.repeat 64#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut cm)
  let (stream1, s4) ← mldsa.keccak.Stream.squeeze stream s3
  let cm1 := to_slice_mut_back s4
  let (o, _) ← halves.pads g.terms.row stream1 count
  ok (cm1, o)

/-- [ogive::block::content]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.content
  (g : group.Group) (pid : Array Std.U8 64#usize) (s : Std.U16)
  (first : Std.U16) (count : Std.Usize) (cms : Slice Std.U8)
  (sums : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8
        ]))
  let f ← frame.h g.terms.form s1
  let s2 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s2
  let s3 ← lift (Array.to_slice pid)
  let f2 ← frame.Framed.part f1 s3
  let f3 ← frame.Framed.word f2 s
  let f4 ← frame.Framed.word f3 first
  let i ← lift (UScalar.cast .U16 count)
  let x ← frame.Framed.word f4 i
  let f5 ← frame.Framed.part x cms
  let f6 ← frame.Framed.part f5 sums
  frame.Framed.public 64#usize f6

/-- [ogive::block::read_sums]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.read_sums_loop.body
  (r : params.Row) (b : Slice Std.U8) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (core.result.Result (alloc.vec.Vec Std.U16) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some m =>
    let i ← len * m
    let i1 ← m + 1#usize
    let i2 ← len * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i, «end» := i2 }
    let r1 ← halves.take_half r s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s1
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U16) (core.convert.FromSame Abort) residual
      ok (done r2)

/-- [ogive::block::read_sums]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.read_sums_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row) (b : Slice Std.U8)
  (len : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  loop
    (fun (iter1, out1) => block.read_sums_loop.body r b len iter1 out1)
    (iter, out)

/-- [ogive::block::read_sums]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.read_sums
  (g : group.Group) (b : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let len ← halves.half_len g.terms.row
  let i ← params.HALF_W
  let i1 ← 2#usize * i
  let i2 ← i1 * count
  let out := alloc.vec.Vec.with_capacity Std.U16 i2
  let i3 := Slice.len b
  let i4 ← 2#usize * count
  let i5 ← i4 * len
  if i3 != i5
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i6 ← 2#usize * count
    block.read_sums_loop { start := 0#usize, «end» := i6 } g.terms.row b len
      out

/-- [ogive::block::all_pads]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.all_pads_loop.body
  (g : group.Group) (pid : Array Std.U8 64#usize) (places : Slice Std.U16)
  (first : Std.U16) (count : Std.Usize) (cms : Slice Std.U8)
  (sds : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (wipe.Wiped (alloc.vec.Vec Std.U16)))) (core.result.Result (alloc.vec.Vec
    (wipe.Wiped (alloc.vec.Vec Std.U16))) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some «at» =>
    let i ← Slice.index_usize places «at»
    let i1 ← params.SEED * «at»
    let i2 ← «at» + 1#usize
    let i3 ← params.SEED * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sds { start := i1, «end» := i3 }
    let (cm, pads) ← block.commitment g pid first count i s
    let s1 ← lift (Array.to_slice cm)
    let i4 ← 64#usize * «at»
    let i5 ← «at» + 1#usize
    let i6 ← 64#usize * i5
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) cms { start := i4, «end» := i6 }
    let b ← wipe.same s1 s2
    if b
    then
      match pads with
      | none => ok (done (core.result.Result.Err Abort.Nobody))
      | some p => let out1 ← alloc.vec.Vec.push out p
                  ok (cont (iter1, out1))
    else ok (done (core.result.Result.Err Abort.Coordinator))

/-- [ogive::block::all_pads]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.all_pads_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (pid : Array Std.U8 64#usize) (places : Slice Std.U16) (first : Std.U16)
  (count : Std.Usize) (cms : Slice Std.U8) (sds : Slice Std.U8)
  (out : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U16))) :
  Result (core.result.Result (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U16))) Abort)
  := do
  loop
    (fun (iter1, out1) => block.all_pads_loop.body g pid places first count cms
      sds iter1 out1)
    (iter, out)

/-- [ogive::block::all_pads]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.all_pads
  (g : group.Group) (pid : Array Std.U8 64#usize) (places : Slice Std.U16)
  (first : Std.U16) (count : Std.Usize) (cms : Slice Std.U8)
  (sds : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U16))) Abort)
  := do
  let i := Slice.len places
  block.all_pads_loop { start := 0#usize, «end» := i } g pid places first count
    cms sds (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U16)))

/-- [ogive::block::opened_sums]: loop body 1:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.opened_sums_loop0_loop0.body
  (sums : Slice Std.U16)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U16))) (m : Std.U32)
  («from» : Array (Array Std.Usize 2#usize) 2#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some p =>
    let i ← params.HALF_W
    let i1 ← p / i
    let pair ← Array.index_usize «from» i1
    let i2 ← params.HALF_W
    let i3 ← i2 * j
    let i4 ← params.HALF_W
    let i5 ← p % i4
    let «at» ← i3 + i5
    let i6 ← Array.index_usize pair 0#usize
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (alloc.vec.Vec Std.U16))) pads i6
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) w
        «at»
    let i8 ← lift (core.convert.num.FromU32U16.from i7)
    let i9 ← Array.index_usize pair 1#usize
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (alloc.vec.Vec Std.U16))) pads i9
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) w1
        «at»
    let i11 ← lift (core.convert.num.FromU32U16.from i10)
    let pad ← halves.add i8 i11 m
    let i12 ← params.HALF_W
    let i13 ← 2#usize * i12
    let i14 ← i13 * j
    let i15 ← i14 + p
    let i16 ← Slice.index_usize sums i15
    let i17 ← lift (core.convert.num.FromU32U16.from i16)
    let i18 ← halves.sub i17 pad m
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) x
        p
    let i19 ← lift (UScalar.cast .U16 i18)
    let x1 := index_mut_back i19
    ok (cont (iter1, x1))

/-- [ogive::block::opened_sums]: loop 1:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.opened_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U16)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U16))) (m : Std.U32)
  («from» : Array (Array Std.Usize 2#usize) 2#usize) (j : Std.Usize)
  (x : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, x1) => block.opened_sums_loop0_loop0.body sums pads m «from» j
      iter1 x1)
    (iter, x)

/-- [ogive::block::opened_sums]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.opened_sums_loop0.body
  (r : params.Row) (sums : Slice Std.U16)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U16))) (m : Std.U32)
  («from» : Array (Array Std.Usize 2#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← params.HALF_W
    let i1 ← 2#usize * i
    let x ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i1
    let i2 ← params.HALF_W
    let i3 ← 2#usize * i2
    let x1 ←
      block.opened_sums_loop0_loop0 { start := 0#usize, «end» := i3 } sums pads
        m «from» j x
    let s := alloc.vec.Vec.deref x1
    let v ← halves.open r s
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [ogive::block::opened_sums]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.opened_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (sums : Slice Std.U16)
  (pads : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U16))) (m : Std.U32)
  («from» : Array (Array Std.Usize 2#usize) 2#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => block.opened_sums_loop0.body r sums pads m «from»
      iter1 out1)
    (iter, out)

/-- [ogive::block::opened_sums]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.opened_sums
  (g : group.Group) (pid : Array Std.U8 64#usize) (places : Slice Std.U16)
  (first : Std.U16) (count : Std.Usize) (cms : Slice Std.U8)
  (sums : Slice Std.U16) (sds : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32
    256#usize))) Abort)
  := do
  let r ← block.all_pads g pid places first count cms sds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let m ← params.Row.modulus g.terms.row
    let «from» ← halves.sources g.terms.form
    let out ←
      block.opened_sums_loop0 { start := 0#usize, «end» := count } g.terms.row
        sums val m «from» (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U32
        256#usize)))
    ok (core.result.Result.Ok out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
      (core.convert.FromSame Abort) residual

/-- [ogive::block::coins]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.coins_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (bytes : wipe.Wiped (alloc.vec.Vec Std.U8))
  (out : wipe.Wiped (Array Std.U64 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (wipe.Wiped (Array Std.U64 64#usize)))
    (wipe.Wiped (Array Std.U64 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let s := alloc.vec.Vec.deref bytes
    let i ← 64#usize * m
    let i1 ← pack.bits_at s i 64#usize
    let a ← Array.update out m i1
    ok (cont (iter1, bytes, a))

/-- [ogive::block::coins]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.coins_loop
  (iter : core.ops.range.Range Std.Usize)
  (bytes : wipe.Wiped (alloc.vec.Vec Std.U8))
  (out : wipe.Wiped (Array Std.U64 64#usize)) :
  Result (wipe.Wiped (Array Std.U64 64#usize))
  := do
  loop
    (fun (iter1, bytes1, out1) => block.coins_loop.body iter1 bytes1 out1)
    (iter, bytes, out)

/-- [ogive::block::coins]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.coins
  (link1 : link.Link) (j : Std.U16) :
  Result (wipe.Wiped (Array Std.U64 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 97#u8, 99#u8, 99#u8, 101#u8, 112#u8, 116#u8 ]))
  let f ← link.Link.stream link1 s
  let f1 ← frame.Framed.word f j
  let bytes ← frame.Framed.stream f1 512#usize
  let a := Array.repeat 64#usize 0#u64
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  block.coins_loop { start := 0#usize, «end» := 64#usize } bytes out

/-- [ogive::block::draw]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.draw
  (g : group.Group) (link1 : link.Link) (toss : Array Std.U8 64#usize)
  (j : Std.U16) :
  Result (Option (keeper.Drawn × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))))
  := do
  let o ← nonce.draw g link1 toss j
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      params.Form.Insts.CoreCmpPartialEqForm.eq g.terms.form params.Form.Three
    if b
    then
      let o1 ← score.noise g link1 toss j
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a := Array.repeat 64#usize 0#u64
        let w ←
          wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
        ok (some ({ y := val.y, noise := val1, coins := w }, val.w))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (keeper.Drawn × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
          256#usize)))) residual
    else
      let a := Array.repeat 3#usize 0#i64
      let w ←
        wipe.Wiped.new (Array.Insts.ZeroizeZeroize 3#usize
          (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
      let w1 ← block.coins link1 j
      ok (some ({ y := val.y, noise := w, coins := w1 }, val.w))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (keeper.Drawn × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))))
      residual

/-- [ogive::block::put_attempt]: loop body 1:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.put_attempt_loop0_loop0.body
  (row : params.Row) (pad : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v p
    let i1 ← lift (core.convert.num.FromU32U16.from i)
    let i2 ← Slice.index_usize pad p
    let i3 ← lift (core.convert.num.FromU32U16.from i2)
    let i4 ← params.Row.modulus row
    let i5 ← halves.add i1 i3 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        p
    let i6 ← lift (UScalar.cast .U16 i5)
    let v1 := index_mut_back i6
    ok (cont (iter1, v1))

/-- [ogive::block::put_attempt]: loop 1:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.put_attempt_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (pad : Slice Std.U16) (v : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, v1) => block.put_attempt_loop0_loop0.body row pad iter1 v1)
    (iter, v)

/-- [ogive::block::put_attempt]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.put_attempt_loop0.body
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec link.Link) (j : Std.U16) (pad : Slice Std.U16)
  (out : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (drawn : alloc.vec.Vec keeper.Drawn)
  (images : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keeper.Drawn) × (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))))) ((Option (alloc.vec.Vec keeper.Drawn)) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i1 ← params.HALF_W
    let v1 ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i1
    let part ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (alloc.vec.Vec (Array Std.U32 256#usize)))) images 0#usize
    let s := alloc.vec.Vec.deref w
    let i2 := alloc.vec.Vec.len images
    let i3 ← i2 - 1#usize
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (alloc.vec.Vec (Array Std.U32 256#usize)))) images i3
    let s1 := alloc.vec.Vec.deref w1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut part)
    let s3 ← halves.code g.terms.row g.terms.form i s s1 s2
    let i4 ← params.HALF_W
    let v2 := deref_mut_back s3
    let v3 ←
      block.put_attempt_loop0_loop0 { start := 0#usize, «end» := i4 }
        g.terms.row pad v2
    let s4 := alloc.vec.Vec.deref v3
    let out1 ← halves.put_half g.terms.row s4 out
    ok (done (some drawn, out1))
  | some m =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link) v m
    let o1 ← block.draw g l a j
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (x, w) := val
      let drawn1 ← alloc.vec.Vec.push drawn x
      let images1 ← alloc.vec.Vec.push images w
      ok (cont (iter1, drawn1, images1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec keeper.Drawn) residual
      ok (done (o2, out))

/-- [ogive::block::put_attempt]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.put_attempt_loop0
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec link.Link) (j : Std.U16)
  (pad : Slice Std.U16) (out : alloc.vec.Vec Std.U8)
  (drawn : alloc.vec.Vec keeper.Drawn)
  (images : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) :
  Result ((Option (alloc.vec.Vec keeper.Drawn)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, drawn1, images1) => block.put_attempt_loop0.body g i a v j pad
      out iter1 drawn1 images1)
    (iter, drawn, images)

/-- [ogive::block::put_attempt]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.put_attempt
  (g : group.Group) (pool1 : pool.Pool) (j : Std.U16) (pad : Slice Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Option (alloc.vec.Vec keeper.Drawn)) × (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len pool1.links
  block.put_attempt_loop0 { start := 0#usize, «end» := i } g pool1.at
    pool1.toss pool1.links j pad out (alloc.vec.Vec.new keeper.Drawn)
    (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))))

/-- [ogive::block::link_pad]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.link_pad
  (s : signer.Signer) (pool1 : pool.Pool) (sender : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let i ← lift (pool1.at ^^^ 2#usize)
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      pool1.places i
  let a ← signer.Signer.key s i1
  let i2 ← lift (core.convert.num.FromU32U16.from sender)
  frame.f 32#usize a frame.LINK i2 pool1.pid

/-- [ogive::block::gate]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.gate
  (s : signer.Signer) (l : Std.U16) (giver : Std.U16)
  (ct1 : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 48#usize))
  := do
  let a ← signer.Signer.key s l
  let i ← lift (core.convert.num.FromU32U16.from giver)
  frame.f 48#usize a frame.GATE i ct1

/-- [ogive::block::link_len]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.link_len (g : group.Group) : Result Std.Usize := do
  let b ←
    params.Form.Insts.CoreCmpPartialEqForm.eq g.terms.form params.Form.Three
  if b
  then ok 0#usize
  else ok 32#usize

/-- [ogive::block::takes_link]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.takes_link (g : group.Group) (pool1 : pool.Pool) : Result Bool := do
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      g.terms.form params.Form.Three
  if b
  then
    let b1 := core.option.Option.is_none pool1.link
    if b1
    then ok true
    else let b2 ← switch.kept switch.Rule.Once
         ok (¬ b2)
  else ok false

/-- [ogive::block::fits_link]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.fits_link
  (g : group.Group) (pool1 : pool.Pool) (link1 : Slice Std.U8) :
  Result Bool
  := do
  let b ←
    params.Form.Insts.CoreCmpPartialEqForm.eq g.terms.form params.Form.Three
  if b
  then ok true
  else
    let b1 ← block.takes_link g pool1
    if b1
    then ok true
    else let s ← lift (Array.to_slice pool1.taken)
         wipe.same link1 s

/-- [ogive::block::own_seed]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.own_seed
  (sds : Slice Std.U8) («at» : Std.Usize) (sd : Array Std.U8 48#usize) :
  Result (Slice Std.U8)
  := do
  let b ← switch.kept switch.Rule.OwnSeed
  if b
  then ok sds
  else
    let i ← params.SEED * «at»
    let i1 ← «at» + 1#usize
    let i2 ← params.SEED * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) sds
        { start := i, «end» := i2 }
    let s1 ← lift (Array.to_slice sd)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    ok (index_mut_back s2)

/-- [ogive::block::{ogive::keeper::Keeper}::take_block]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.Keeper.take_block_loop.body
  (self : keeper.Keeper) (pool1 : Array Std.U8 16#usize) (first : Std.U16)
  («at» : Std.Usize) :
  Result (ControlFlow Std.Usize (signer.Signer × (alloc.vec.Vec pool.Pool) ×
    (alloc.vec.Vec block.Block) × (alloc.vec.Vec keeper.Attempt) ×
    (alloc.vec.Vec list.List) × (alloc.vec.Vec (Array Std.U8 16#usize)) ×
    Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.blocks
  if «at» < i
  then
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice block.Block)
        self.blocks «at»
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 b.pool pool1
    if b1
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice block.Block)
          self.blocks «at»
      if b2.first != first
      then let at1 ← «at» + 1#usize
           ok (cont at1)
      else
        ok (done (self.s, self.pools, self.blocks, self.free, self.lists,
          self.named, «at»))
  else
    ok (done (self.s, self.pools, self.blocks, self.free, self.lists,
      self.named, «at»))

/-- [ogive::block::{ogive::keeper::Keeper}::take_block]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.Keeper.take_block_loop
  (self : keeper.Keeper) (pool1 : Array Std.U8 16#usize) (first : Std.U16)
  («at» : Std.Usize) :
  Result (signer.Signer × (alloc.vec.Vec pool.Pool) × (alloc.vec.Vec
    block.Block) × (alloc.vec.Vec keeper.Attempt) × (alloc.vec.Vec list.List) ×
    (alloc.vec.Vec (Array Std.U8 16#usize)) × Std.Usize)
  := do
  loop
    (fun at1 => block.Keeper.take_block_loop.body self pool1 first at1)
    «at»

/-- [ogive::block::{ogive::keeper::Keeper}::take_block]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.Keeper.take_block
  (self : keeper.Keeper) (pool1 : Array Std.U8 16#usize) (first : Std.U16) :
  Result ((core.result.Result block.Block Abort) × keeper.Keeper)
  := do
  let (s, v, v1, v2, v3, v4, «at») ←
    block.Keeper.take_block_loop self pool1 first 0#usize
  let i := alloc.vec.Vec.len v1
  if «at» < i
  then
    let (b, v5) ← alloc.vec.Vec.remove Global v1 «at»
    ok (core.result.Result.Ok b,
      { s, pools := v, blocks := v5, free := v2, lists := v3, named := v4 })
  else
    ok (core.result.Result.Err Abort.Refused,
      { s, pools := v, blocks := v1, free := v2, lists := v3, named := v4 })

/-- [ogive::block::{ogive::keeper::Keeper}::committed]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.Keeper.committed_loop.body
  (first : Std.U16) (count : Std.Usize) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 64#usize) (i3 : Std.U16)
  (a6 : Array Std.U8 64#usize) (i4 : Std.U16) (v4 : alloc.vec.Vec Std.U16)
  (i5 : Std.Usize) (a7 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec link.Link)
  (v6 : alloc.vec.Vec rime.parts.Vector) (i6 : Std.U16) (i7 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 32#usize))
  (w1 : wipe.Wiped (alloc.vec.Vec pool.Kit)) (i8 : Std.U16)
  (o : Option (wipe.Wiped (Array Std.U8 32#usize)))
  (a8 : Array Std.U8 32#usize) (a9 : Array Std.U8 48#usize)
  (cm : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (pads : wipe.Wiped (alloc.vec.Vec Std.U16)) (out : alloc.vec.Vec Std.U8)
  (drawn : alloc.vec.Vec (alloc.vec.Vec keeper.Drawn)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec keeper.Drawn))) (Option (block.Block × (alloc.vec.Vec
    Std.U8))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    let a10 ←
      pool.Pool.name
        {
          gid := a5,
          i := i3,
          pid := a6,
          set := i4,
          places := v4,
          «at» := i5,
          toss := a7,
          links := v5,
          shares := v6,
          attempts := i6,
          next := i7,
          common := w,
          kits := w1,
          counter := i8,
          link := o,
          taken := a8
        }
    ok (done (some
      ({ pool := a10, first, count, sd := a9, cm, drawn, opened := none },
      out)))
  | some m1 =>
    let i9 ← lift (UScalar.cast .U16 m1)
    let i10 ← first + i9
    let i11 ← params.HALF_W
    let i12 ← i11 * m1
    let i13 ← m1 + 1#usize
    let i14 ← params.HALF_W
    let i15 ← i14 * i13
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
        pads { start := i12, «end» := i15 }
    let (o2, out1) ←
      block.put_attempt
        {
          terms :=
            { form := f, row := r, t := i, n := i1, team := i2, blocks := v },
          did := a,
          gid := a1,
          sid := a2,
          ids := v1,
          images := v2,
          a := m,
          pk := v3,
          tr := a3,
          «public» := pk,
          steering := s,
          sampler := s1,
          scale := s2,
          trials := a4
        }
        {
          gid := a5,
          i := i3,
          pid := a6,
          set := i4,
          places := v4,
          «at» := i5,
          toss := a7,
          links := v5,
          shares := v6,
          attempts := i6,
          next := i7,
          common := w,
          kits := w1,
          counter := i8,
          link := o,
          taken := a8
        } i10 s3 out
    match o2 with
    | none => ok (done none)
    | some x =>
      let drawn1 ← alloc.vec.Vec.push drawn x
      ok (cont (iter1, pads, out1, drawn1))

/-- [ogive::block::{ogive::keeper::Keeper}::committed]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.Keeper.committed_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.U16) (count : Std.Usize)
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 64#usize) (i3 : Std.U16)
  (a6 : Array Std.U8 64#usize) (i4 : Std.U16) (v4 : alloc.vec.Vec Std.U16)
  (i5 : Std.Usize) (a7 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec link.Link)
  (v6 : alloc.vec.Vec rime.parts.Vector) (i6 : Std.U16) (i7 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 32#usize))
  (w1 : wipe.Wiped (alloc.vec.Vec pool.Kit)) (i8 : Std.U16)
  (o : Option (wipe.Wiped (Array Std.U8 32#usize)))
  (a8 : Array Std.U8 32#usize) (a9 : Array Std.U8 48#usize)
  (cm : Array Std.U8 64#usize) (pads : wipe.Wiped (alloc.vec.Vec Std.U16))
  (out : alloc.vec.Vec Std.U8)
  (drawn : alloc.vec.Vec (alloc.vec.Vec keeper.Drawn)) :
  Result (Option (block.Block × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, pads1, out1, drawn1) => block.Keeper.committed_loop.body first
      count f r i i1 i2 v a a1 a2 v1 v2 m v3 a3 pk s s1 s2 a4 a5 i3 a6 i4 v4 i5
      a7 v5 v6 i6 i7 w w1 i8 o a8 a9 cm iter1 pads1 out1 drawn1)
    (iter, pads, out, drawn)

/-- [ogive::block::{ogive::keeper::Keeper}::committed]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.Keeper.committed
  (self : keeper.Keeper) («at» : Std.Usize) (first : Std.U16)
  (count : Std.Usize) :
  Result (core.result.Result (Option (block.Block × (alloc.vec.Vec Std.U8)))
    Abort)
  := do
  let pool1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool)
      self.pools «at»
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 116#u8, 111#u8, 107#u8, 101#u8, 110#u8 ]))
  let f ← frame.h self.s.g.terms.form s
  let s1 ← lift (Array.to_slice self.s.g.gid)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice pool1.pid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 first
  let i ← lift (UScalar.cast .U16 count)
  let x ← frame.Framed.word f3 i
  let a ← signer.Signer.key self.s self.s.i
  let f4 ← frame.Framed.word x self.s.i
  let a1 ← frame.Framed.public 64#usize f4
  let sd ← frame.f 48#usize a frame.TAG 0#u32 a1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sd ()
  let (cm, pads) ← block.commitment self.s.g pool1.pid first count self.s.i s3
  match pads with
  | none => ok (core.result.Result.Err Abort.Nobody)
  | some p =>
    let s4 ← lift (Array.to_slice cm)
    ct.open_slice core.marker.CopyU8 s4
    let s5 ← lift (Array.to_slice cm)
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
    let o ←
      block.Keeper.committed_loop { start := 0#usize, «end» := count } first
        count self.s.g.terms.form self.s.g.terms.row self.s.g.terms.t
        self.s.g.terms.n self.s.g.terms.team self.s.g.terms.blocks self.s.g.did
        self.s.g.gid self.s.g.sid self.s.g.ids self.s.g.images self.s.g.a
        self.s.g.pk self.s.g.tr self.s.g.public self.s.g.steering
        self.s.g.sampler self.s.g.scale self.s.g.trials pool1.gid pool1.i
        pool1.pid pool1.set pool1.places pool1.at pool1.toss pool1.links
        pool1.shares pool1.attempts pool1.next pool1.common pool1.kits
        pool1.counter pool1.link pool1.taken sd cm p out (alloc.vec.Vec.new
        (alloc.vec.Vec keeper.Drawn))
    ok (core.result.Result.Ok o)

/-- [ogive::block::{ogive::keeper::Keeper}::commit]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.Keeper.commit
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← block.read_head r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let («name», first, count) := val
    let r3 ← pack.Reader.done r2 request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r4 ← keeper.Keeper.pool self «name»
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i ← lift (core.convert.num.FromUsizeU16.from first)
        let «end» ← i + count
        let (self1, fits) ←
          if count >= 1#usize
          then
            if count <= params.BLOCK
            then
              do
              let p ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  pool.Pool) self.pools val1
              let i1 ← lift (core.convert.num.FromUsizeU16.from p.attempts)
              ok (self, decide («end» <= i1))
            else ok (self, false)
          else ok (self, false)
        if fits
        then
          let p ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              pool.Pool) self1.pools val1
          if first < p.next
          then ok (core.result.Result.Err Abort.Refused, self1)
          else
            let b ← keeper.Keeper.room_for_block self1 count
            if b
            then
              let (p1, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  pool.Pool) self1.pools val1
              let i1 ← lift (UScalar.cast .U16 «end»)
              let v := index_mut_back { p1 with next := i1 }
              let r5 ←
                block.Keeper.committed { self1 with pools := v } val1 first
                  count
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                match val2 with
                | none =>
                  let self2 ←
                    keeper.Keeper.forget { self1 with pools := v } «name»
                  ok (core.result.Result.Err Abort.Nobody, self2)
                | some x =>
                  let (block1, out) := x
                  let pool1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      pool.Pool) v val1
                  let b1 ←
                    core.cmp.PartialEq.ne.trait_default
                      params.Form.Insts.CoreCmpPartialEqForm
                      self1.s.g.terms.form params.Form.Three
                  let out1 ←
                    if b1
                    then
                      do
                      let key ← block.link_pad self1.s pool1 self1.s.i
                      let i2 ← lift (pool1.at ^^^ 2#usize)
                      let mate ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice Std.U16)
                          pool1.places i2
                      let (s, index_mut_back1) ←
                        core.array.Array.index_mut
                          (core.ops.index.IndexMutSlice
                          (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                          key ()
                      let l ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice link.Link)
                          pool1.links 0#usize
                      let s1 ←
                        lift (Array.to_slice
                          (Array.make 4#usize [
                            108#u8, 105#u8, 110#u8, 107#u8
                            ]))
                      let f ← link.Link.stream l s1
                      let f1 ← frame.Framed.word f mate
                      let w ← frame.Framed.secret 32#usize f1
                      let s2 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w
                          ()
                      let s3 ← wipe.xor s s2
                      let a := index_mut_back1 s3
                      let s4 ←
                        core.array.Array.index (core.ops.index.IndexSlice
                          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a
                          ()
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
                    else ok out
                  let v1 ← alloc.vec.Vec.push self1.blocks block1
                  ok (core.result.Result.Ok out1,
                    { self1 with pools := v, blocks := v1 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r6, { self1 with pools := v })
            else ok (core.result.Result.Err Abort.Refused, self1)
        else ok (core.result.Result.Err Abort.Refused, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r5, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r3, self)

/-- [ogive::block::{ogive::keeper::Keeper}::open]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.Keeper.open_loop.body
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (v7 : alloc.vec.Vec Std.U16) (ct1 : Array Std.U8 64#usize)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v8 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v8)
  | some m1 =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others m1
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v7 i4
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U8) v8 { «end» := params.SEED }
    let w1 ←
      block.gate
        {
          g :=
            {
              terms :=
                { form := f, row := r, t := i, n := i1, team := i2, blocks := v
                },
              did := a,
              gid := a1,
              sid := a2,
              ids := v1,
              images := v2,
              a := m,
              pk := v3,
              tr := a3,
              «public» := pk,
              steering := s,
              sampler := s1,
              scale := s2,
              trials := a4
            },
          i := i3,
          keys := v4,
          held := v5,
          seeds := w,
          pieces := v6,
          _fill := a5
        } l l ct1
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
    let s5 ← wipe.xor s3 s4
    let v9 := index_mut_back s5
    let w2 ←
      block.gate
        {
          g :=
            {
              terms :=
                { form := f, row := r, t := i, n := i1, team := i2, blocks := v
                },
              did := a,
              gid := a1,
              sid := a2,
              ids := v1,
              images := v2,
              a := m,
              pk := v3,
              tr := a3,
              «public» := pk,
              steering := s,
              sampler := s1,
              scale := s2,
              trials := a4
            },
          i := i3,
          keys := v4,
          held := v5,
          seeds := w,
          pieces := v6,
          _fill := a5
        } l i3 ct1
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w2 ()
    let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9 s6
    ok (cont (iter1, v10))

/-- [ogive::block::{ogive::keeper::Keeper}::open]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.Keeper.open_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (i3 : Std.U16)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.U16) (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec rime.parts.Vector) (a5 : Array Std.U8 14#usize)
  (v7 : alloc.vec.Vec Std.U16) (ct1 : Array Std.U8 64#usize)
  (others : alloc.vec.Vec Std.Usize) (v8 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v9) => block.Keeper.open_loop.body f r i i1 i2 v a a1 a2 v1 v2
      m v3 a3 pk s s1 s2 a4 i3 v4 v5 w v6 a5 v7 ct1 others iter1 v9)
    (iter, v8)

/-- [ogive::block::{ogive::keeper::Keeper}::open]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.Keeper.open
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← block.read_head r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let («name», first, count) := val
    let (r3, self1) ← block.Keeper.take_block self «name» first
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r4 ← keeper.Keeper.pool self1 «name»
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        if count != val1.count
        then ok (core.result.Result.Err Abort.Refused, self1)
        else
          let b := core.option.Option.is_some val1.opened
          if b
          then ok (core.result.Result.Err Abort.Refused, self1)
          else
            let pool1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                pool.Pool) self1.pools val2
            let i := alloc.vec.Vec.len pool1.places
            let i1 ← 64#usize * i
            let (r5, r6) ← pack.Reader.take r2 request i1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let i2 ← 2#usize * count
              let i3 ← halves.half_len self1.s.g.terms.row
              let i4 ← i2 * i3
              let (r7, r8) ← pack.Reader.take r6 request i4
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let takes ← block.takes_link self1.s.g pool1
                let i5 ← block.link_len self1.s.g
                let (r9, r10) ← pack.Reader.take r8 request i5
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let r11 ← pack.Reader.done r10 request
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r11
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let i6 ← 64#usize * pool1.at
                    let i7 ← pool1.at + 1#usize
                    let i8 ← 64#usize * i7
                    let s ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        val3 { start := i6, «end» := i8 }
                    let s1 ← lift (Array.to_slice val1.cm)
                    let b1 ← wipe.same s s1
                    if b1
                    then
                      let s2 := alloc.vec.Vec.deref val5
                      let b2 ← block.fits_link self1.s.g pool1 s2
                      if b2
                      then
                        let s3 := alloc.vec.Vec.deref val4
                        let r12 ← block.read_sums self1.s.g s3 count
                        let cf7 ←
                          core.result.Result.Insts.CoreOpsTry.branch r12
                        match cf7 with
                        | core.ops.control_flow.ControlFlow.Continue val6 =>
                          let s4 := alloc.vec.Vec.deref val3
                          let s5 := alloc.vec.Vec.deref val4
                          let ct1 ←
                            block.content self1.s.g pool1.pid pool1.set first
                              count s4 s5
                          let others ←
                            link.partners self1.s.g.terms.form pool1.at
                          let i9 := alloc.vec.Vec.len others
                          let i10 ← 1#usize + i9
                          let i11 ← params.SEED * i10
                          let v := alloc.vec.Vec.with_capacity Std.U8 i11
                          let out ←
                            wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                              (zeroize.Zeroize.Blanket
                              U8.Insts.ZeroizeDefaultIsZeroes)) v
                          let a := val1.sd
                          let s6 ←
                            core.array.Array.index (core.ops.index.IndexSlice
                              (core.slice.index.SliceIndexRangeFullSlice
                              Std.U8)) a ()
                          let v1 ←
                            alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                              out s6
                          let i12 := alloc.vec.Vec.len others
                          let v2 ←
                            block.Keeper.open_loop
                              { start := 0#usize, «end» := i12 }
                              self1.s.g.terms.form self1.s.g.terms.row
                              self1.s.g.terms.t self1.s.g.terms.n
                              self1.s.g.terms.team self1.s.g.terms.blocks
                              self1.s.g.did self1.s.g.gid self1.s.g.sid
                              self1.s.g.ids self1.s.g.images self1.s.g.a
                              self1.s.g.pk self1.s.g.tr self1.s.g.public
                              self1.s.g.steering self1.s.g.sampler
                              self1.s.g.scale self1.s.g.trials self1.s.i
                              self1.s.keys self1.s.held self1.s.seeds
                              self1.s.pieces self1.s._fill pool1.places ct1
                              others v1
                          let v3 ←
                            if takes
                            then
                              do
                              let i13 ← lift (pool1.at ^^^ 2#usize)
                              let i14 ←
                                alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexUsizeSlice
                                  Std.U16) pool1.places i13
                              let key ← block.link_pad self1.s pool1 i14
                              let (s7, index_mut_back) ←
                                core.array.Array.index_mut
                                  (core.ops.index.IndexMutSlice
                                  (core.slice.index.SliceIndexRangeFullSlice
                                  Std.U8)) key ()
                              let s8 := alloc.vec.Vec.deref val5
                              let s9 ← wipe.xor s7 s8
                              let a1 := index_mut_back s9
                              let (p, index_mut_back1) ←
                                alloc.vec.Vec.index_mut
                                  (core.slice.index.SliceIndexUsizeSlice
                                  pool.Pool) self1.pools val2
                              let v4 :=
                                index_mut_back1 { p with link := (some a1) }
                              let (p1, index_mut_back2) ←
                                alloc.vec.Vec.index_mut
                                  (core.slice.index.SliceIndexUsizeSlice
                                  pool.Pool) v4 val2
                              let (s10, to_slice_mut_back) ←
                                lift (Array.to_slice_mut p1.taken)
                              let s11 := alloc.vec.Vec.deref val5
                              let s12 ←
                                core.slice.Slice.copy_from_slice
                                  core.marker.CopyU8 s10 s11
                              let a2 := to_slice_mut_back s12
                              ok (index_mut_back2 { p1 with taken := a2 })
                            else ok self1.pools
                          let v4 ←
                            alloc.vec.Vec.push self1.blocks
                              { val1 with opened := (some (val3, val6, ct1)) }
                          let s7 := alloc.vec.Vec.deref v2
                          let v5 ←
                            alloc.slice.Slice.to_vec core.clone.CloneU8 s7
                          ok (core.result.Result.Ok v5,
                            { self1 with pools := v3, blocks := v4 })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r13 ←
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              (alloc.vec.Vec Std.U8) (core.convert.FromSame
                              Abort) residual
                          ok (r13, self1)
                      else ok (core.result.Result.Err Abort.Refused, self1)
                    else ok (core.result.Result.Err Abort.Coordinator, self1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r12 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                        residual
                    ok (r12, self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r11 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                      residual
                  ok (r11, self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r9, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r7, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r5, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r4, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r3, self)

/-- [ogive::block::{ogive::keeper::Keeper}::take]: loop body 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop_body]
def _root_.ogive.block.Keeper.take_loop.body
  («name» : Array Std.U8 16#usize) (first : Std.U16) (set : Std.U16)
  (ct1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec keeper.Attempt)
  (v1 : alloc.vec.Vec (alloc.vec.Vec keeper.Drawn))
  (w : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keeper.Attempt) × (alloc.vec.Vec (alloc.vec.Vec keeper.Drawn)) ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))) (alloc.vec.Vec
    keeper.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let (w1, w2) ← alloc.vec.Vec.remove Global w 0#usize
    let (drawn, v2) ← alloc.vec.Vec.remove Global v1 0#usize
    let i ← lift (UScalar.cast .U16 m)
    let i1 ← first + i
    let v3 ←
      alloc.vec.Vec.push v
        ({ pool := «name», set, j := i1, ct := ct1, w := w1, drawn } :
        keeper.Attempt)
    ok (cont (iter1, v3, v2, w2))

/-- [ogive::block::{ogive::keeper::Keeper}::take]: loop 0:
    Source: 'ogive/src/block.rs' -/
@[rust_loop]
def _root_.ogive.block.Keeper.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keeper.Attempt)
  («name» : Array Std.U8 16#usize) (first : Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec keeper.Drawn)) (set : Std.U16)
  (ct1 : Array Std.U8 64#usize)
  (w : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (alloc.vec.Vec keeper.Attempt)
  := do
  loop
    (fun (iter1, v2, v3, w1) => block.Keeper.take_loop.body «name» first set
      ct1 iter1 v2 v3 w1)
    (iter, v, v1, w)

/-- [ogive::block::{ogive::keeper::Keeper}::take]:
    Source: 'ogive/src/block.rs' -/
def _root_.ogive.block.Keeper.take
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keeper.Keeper)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← block.read_head r request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let («name», first, count) := val
    let (r3, self1) ← block.Keeper.take_block self «name» first
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r4 ← keeper.Keeper.pool self1 «name»
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let pool1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool)
            self1.pools val2
        let (o, _) := core.option.Option.take val1.opened
        match o with
        | none => ok (core.result.Result.Err Abort.Refused, self1)
        | some x =>
          let (cms, sums, ct1) := x
          if count != val1.count
          then ok (core.result.Result.Err Abort.Refused, self1)
          else
            let i := alloc.vec.Vec.len pool1.places
            let i1 ← params.SEED * i
            let (r5, r6) ← pack.Reader.take r2 request i1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r7 ← pack.Reader.done r6 request
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val3)
                let a := val1.sd
                let s1 ← block.own_seed s pool1.at a
                let s2 := alloc.vec.Vec.deref pool1.places
                let s3 := alloc.vec.Vec.deref cms
                let s4 := alloc.vec.Vec.deref sums
                let val4 := deref_mut_back s1
                let s5 := alloc.vec.Vec.deref val4
                let r8 ←
                  block.opened_sums self1.s.g pool1.pid s2 first count s3 s4 s5
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let v ←
                    block.Keeper.take_loop { start := 0#usize, «end» := count }
                      self1.free «name» first val1.drawn pool1.set ct1 val5
                  ok (core.result.Result.Ok (), { self1 with free := v })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r9 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame Abort) residual
                  ok (r9, self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r8, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r7, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r5, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r4, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self)

end ogive
