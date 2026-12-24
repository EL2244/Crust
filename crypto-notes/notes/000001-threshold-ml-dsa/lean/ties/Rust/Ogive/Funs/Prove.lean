-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Circuit
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.Wires
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::prove::passed]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.passed
  {T : Type} (x : core.result.Result T nunatak.Abort) :
  Result (core.result.Result T Abort)
  := do
  match x with
  | core.result.Result.Ok x1 => ok (core.result.Result.Ok x1)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::prove::coins]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.coins
  (pid : Array Std.U8 64#usize) (prover : Std.U16) (chain1 : Slice Std.U8)
  (n : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
  let f ← frame.h params.Form.Three s
  let s1 ← lift (Array.to_slice pid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 prover
  let i ← n + 1#usize
  let i1 ← 64#usize * i
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) chain1 { «end» := i1 }
  let f3 ← frame.Framed.part f2 s2
  frame.Framed.open f3

/-- [ogive::prove::point]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.point
  (pid : Array Std.U8 64#usize) (prover : Std.U16) (chain1 : Slice Std.U8)
  (n : Std.Usize) :
  Result nunatak.field.Gf256
  := do
  let s ← prove.coins pid prover chain1 n
  let (g, _) ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.coin s
  ok g

/-- [ogive::prove::coin]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.coin
  (pid : Array Std.U8 64#usize) (prover : Std.U16) (chain1 : Slice Std.U8)
  (n : Std.Usize) :
  Result (nunatak.proof.Coin nunatak.field.Gf256)
  := do
  if n > 0#usize
  then let g ← prove.point pid prover chain1 n
       ok (nunatak.proof.Coin.Point g)
  else
    let «name» := Array.repeat 64#usize 0#u8
    let s ← prove.coins pid prover chain1 0#usize
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
    let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
    let name1 := to_slice_mut_back s2
    let w ← wipe.cut 64#usize chain1 0#usize
    ok (nunatak.proof.Coin.Oracle name1 w)

/-- [ogive::prove::with_second]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.with_second
  (link1 : link.Link) (prover : Std.U16) : Result mldsa.keccak.Stream := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 115#u8, 101#u8, 99#u8, 111#u8,
        110#u8, 100#u8
        ]))
  let f ← link.Link.stream link1 s
  let f1 ← frame.Framed.word f prover
  frame.Framed.open f1

/-- [ogive::prove::with_first]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.with_first
  (link1 : link.Link) (prover : Std.U16) : Result mldsa.keccak.Stream := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 102#u8, 105#u8, 114#u8, 115#u8,
        116#u8
        ]))
  let f ← link.Link.stream link1 s
  let f1 ← frame.Framed.word f prover
  frame.Framed.open f1

/-- [ogive::prove::digest]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.digest
  (link1 : link.Link) (pid : Array Std.U8 64#usize) (prover : Std.U16)
  (bytes : Slice Std.U8) (chain1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 111#u8, 111#u8, 108#u8, 47#u8, 115#u8, 97#u8, 108#u8, 116#u8
        ]))
  let f ← link.Link.stream link1 s
  let f1 ← frame.Framed.word f prover
  let salt ← frame.Framed.secret 32#usize f1
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 114#u8, 111#u8, 111#u8, 102#u8 ]))
  let f2 ← frame.h params.Form.Three s1
  let s2 ← lift (Array.to_slice pid)
  let f3 ← frame.Framed.part f2 s2
  let f4 ← frame.Framed.word f3 prover
  let i := alloc.vec.Vec.len chain1
  let i1 ← i / 64#usize
  let i2 ← lift (UScalar.cast .U16 i1)
  let head ← frame.Framed.word f4 i2
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) salt ()
  let f5 ← frame.Framed.part head s3
  let f6 ← frame.Framed.part f5 bytes
  let w ← frame.Framed.secret 64#usize f6
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 chain1 s4

/-- [ogive::prove::lens]: loop body 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop_body]
def _root_.ogive.prove.lens_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let (i, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        out n
    let i1 ← i * 32#usize
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [ogive::prove::lens]: loop 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop]
def _root_.ogive.prove.lens_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => prove.lens_loop.body iter1 out1)
    (iter, out)

/-- [ogive::prove::lens]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.lens
  (program : circuit.Program) (kits : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← kits / nunatak.params.LANES
  let i1 ← circuit.Program.slots program
  let i2 ← i * i1
  let out ← nunatak.proof.sent i2
  let i3 := alloc.vec.Vec.len out
  prove.lens_loop { start := 0#usize, «end» := i3 } out

/-- [ogive::prove::levels_len]: loop body 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop_body]
def _root_.ogive.prove.levels_len_loop.body
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some n =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        n
    let sum1 ← sum + i
    ok (cont (iter1, sum1))

/-- [ogive::prove::levels_len]: loop 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop]
def _root_.ogive.prove.levels_len_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => prove.levels_len_loop.body all iter1 sum1)
    (iter, sum)

/-- [ogive::prove::levels_len]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.levels_len
  (program : circuit.Program) (kits : Std.Usize) : Result Std.Usize := do
  let all ← prove.lens program kits
  let i := alloc.vec.Vec.len all
  prove.levels_len_loop { start := 0#usize, «end» := i } all 0#usize

/-- [ogive::prove::CHAIN]
    Source: 'ogive/src/prove.rs' -/
@[global_simps, irreducible]
def _root_.ogive.prove.CHAIN : Result Std.Usize := do
  let i ← nunatak.params.LEVELS + 1#usize
  64#usize * i

/-- [ogive::prove::prover]: loop body 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop_body]
def _root_.ogive.prove.prover_loop.body
  (links : Slice link.Link) (pid : Array Std.U8 64#usize) (i : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (p : nunatak.proof.Prover nunatak.field.Gf256 Std.U8)
  (first : mldsa.keccak.Stream) (second : mldsa.keccak.Stream)
  (v : alloc.vec.Vec Std.U8) (levels : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (nunatak.proof.Prover
    nunatak.field.Gf256 Std.U8) × mldsa.keccak.Stream × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U8) × (wipe.Wiped (alloc.vec.Vec Std.U8)))
    (core.result.Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (levels, v)))
  | some n =>
    let s := alloc.vec.Vec.deref v
    let c ← prove.coin pid i s n
    let (r, p1, first1, second1) ←
      nunatak.proof.Prover.level nunatak.field.Gf256.Insts.NunatakFieldFieldU8
        p c first second
    let r1 ← prove.passed r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let level ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
      let l ← Slice.index_usize links 0#usize
      let s1 := alloc.vec.Vec.deref level
      let v1 ← prove.digest l pid i s1 v
      let s2 := alloc.vec.Vec.deref level
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 levels s2
      ok (cont (iter1, p1, first1, second1, v1, v2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec
          Std.U8))) (core.convert.FromSame Abort) residual
      ok (done r2)

/-- [ogive::prove::prover]: loop 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop]
def _root_.ogive.prove.prover_loop
  (iter : core.ops.range.Range Std.Usize) (links : Slice link.Link)
  (pid : Array Std.U8 64#usize) (i : Std.U16)
  (p : nunatak.proof.Prover nunatak.field.Gf256 Std.U8)
  (first : mldsa.keccak.Stream) (second : mldsa.keccak.Stream)
  (v : alloc.vec.Vec Std.U8) (levels : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  loop
    (fun (iter1, p1, first1, second1, v1, levels1) => prove.prover_loop.body
      links pid i iter1 p1 first1 second1 v1 levels1)
    (iter, p, first, second, v, levels)

/-- [ogive::prove::prover]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.prover
  (w : wires.Wires) (links : Slice link.Link) (pid : Array Std.U8 64#usize)
  (i : Std.U16) :
  Result (core.result.Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let shape ← wires.Wires.shape w
  let w1 ← wires.Wires.factors w 1#usize 0#usize
  let s := alloc.vec.Vec.deref w1
  let w2 ← wires.Wires.factors w 0#usize 1#usize
  let s1 := alloc.vec.Vec.deref w2
  let r ←
    nunatak.proof.Prover.new nunatak.field.Gf256.Insts.NunatakFieldFieldU8
      shape s s1
  let r1 ← prove.passed r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let l ← Slice.index_usize links 1#usize
    let first ← prove.with_first l i
    let l1 ← Slice.index_usize links 0#usize
    let second ← prove.with_second l1 i
    let i1 ← prove.CHAIN
    let v := alloc.vec.Vec.with_capacity Std.U8 i1
    let chain1 ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i2 ← wires.Wires.count w
    let i3 ← prove.levels_len w.program i2
    let v1 := alloc.vec.Vec.with_capacity Std.U8 i3
    let levels ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let l2 ← Slice.index_usize links 0#usize
    let w3 ← wires.Wires.sent w 0#usize
    let s2 := alloc.vec.Vec.deref w3
    let v2 ← prove.digest l2 pid i s2 chain1
    prove.prover_loop { start := 0#usize, «end» := nunatak.params.LEVELS }
      links pid i val first second v2 levels
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec
      Std.U8))) (core.convert.FromSame Abort) residual

/-- [ogive::prove::PAIR]
    Source: 'ogive/src/prove.rs' -/
@[global_simps, irreducible] def _root_.ogive.prove.PAIR : Std.Usize := 96#usize

/-- [ogive::prove::pair_bytes]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.pair_bytes
  (pair : (nunatak.field.Gf256 × nunatak.field.Gf256))
  (last : nunatak.field.Gf256) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 prove.PAIR
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (g, g1) := pair
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) out { «end» := 32#usize }
  let s1 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes g s
  let v1 := index_mut_back s1
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      v1 { start := 32#usize, «end» := 64#usize }
  let s3 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes g1 s2
  let v2 := index_mut_back1 s3
  let (s4, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) v2 { start := 64#usize }
  let s5 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes last s4
  let v3 := index_mut_back2 s5
  ok v3

/-- [ogive::prove::second]: loop body 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop_body]
def _root_.ogive.prove.second_loop.body
  (link1 : link.Link) (pid : Array Std.U8 64#usize) (prover : Std.U16)
  (levels : Slice Std.U8) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : nunatak.proof.Second nunatak.field.Gf256 Std.U8)
  (stream : mldsa.keccak.Stream) (fine : Bool) (v1 : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (nunatak.proof.Second
    nunatak.field.Gf256 Std.U8) × mldsa.keccak.Stream × Bool × (alloc.vec.Vec
    Std.U8) × Std.Usize) ((nunatak.proof.Second nunatak.field.Gf256 Std.U8) ×
    Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, fine, v1))
  | some n =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        n
    let i1 ← «at» + i
    let level ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) levels { start := «at», «end» := i1 }
    let (v2, stream1, fine1) ←
      if fine
      then
        do
        let s := alloc.vec.Vec.deref v1
        let c ← prove.coin pid prover s n
        let (r, v3, stream2) ←
          nunatak.proof.Second.level
            nunatak.field.Gf256.Insts.NunatakFieldFieldU8 v c level stream
        let fine2 ← core.result.Result.is_ok r
        ok (v3, stream2, fine2)
      else ok (v, stream, false)
    let v3 ← prove.digest link1 pid prover level v1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        n
    let at1 ← «at» + i2
    ok (cont (iter1, v2, stream1, fine1, v3, at1))

/-- [ogive::prove::second]: loop 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop]
def _root_.ogive.prove.second_loop
  (iter : core.ops.range.Range Std.Usize) (link1 : link.Link)
  (pid : Array Std.U8 64#usize) (prover : Std.U16) (levels : Slice Std.U8)
  (v : nunatak.proof.Second nunatak.field.Gf256 Std.U8)
  (stream : mldsa.keccak.Stream) (fine : Bool) (v1 : alloc.vec.Vec Std.U8)
  (all : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result ((nunatak.proof.Second nunatak.field.Gf256 Std.U8) × Bool ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v2, stream1, fine1, v3, at1) => prove.second_loop.body link1
      pid prover levels all iter1 v2 stream1 fine1 v3 at1)
    (iter, v, stream, fine, v1, «at»)

/-- [ogive::prove::second]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.second
  (w : wires.Wires) (link1 : link.Link) (pid : Array Std.U8 64#usize)
  (prover : Std.U16) (levels : Slice Std.U8) :
  Result (core.result.Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let s ← wires.Wires.shape w
  let w1 ← wires.Wires.factors w 1#usize 1#usize
  let s1 := alloc.vec.Vec.deref w1
  let w2 ← wires.Wires.rests w 1#usize
  let s2 := alloc.vec.Vec.deref w2
  let r ←
    nunatak.proof.Second.new nunatak.field.Gf256.Insts.NunatakFieldFieldU8 s s1
      s2
  let r1 ← prove.passed r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let stream ← prove.with_second link1 prover
    let i ← prove.CHAIN
    let v := alloc.vec.Vec.with_capacity Std.U8 i
    let chain1 ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i1 ← wires.Wires.count w
    let all ← prove.lens w.program i1
    let w3 ← wires.Wires.sent w 1#usize
    let s3 := alloc.vec.Vec.deref w3
    let v1 ← prove.digest link1 pid prover s3 chain1
    let (v2, fine, v3) ←
      prove.second_loop { start := 0#usize, «end» := nunatak.params.LEVELS }
        link1 pid prover levels val stream true v1 all 0#usize
    if fine
    then
      let s4 := alloc.vec.Vec.deref v3
      let last ← prove.point pid prover s4 nunatak.params.LEVELS
      let r2 ←
        nunatak.proof.Second.finish
          nunatak.field.Gf256.Insts.NunatakFieldFieldU8 v2 last
      let r3 ← prove.passed r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let pair ← prove.pair_bytes val1 last
        ok (core.result.Result.Ok (v3, pair))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec
          Std.U8))) (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec
      Std.U8))) (core.convert.FromSame Abort) residual

/-- [ogive::prove::first]: loop body 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop_body]
def _root_.ogive.prove.first_loop.body
  (pid : Array Std.U8 64#usize) (prover : Std.U16) (chain1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : nunatak.proof.First nunatak.field.Gf256 Std.U8)
  (stream : mldsa.keccak.Stream) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (nunatak.proof.First
    nunatak.field.Gf256 Std.U8) × mldsa.keccak.Stream × Bool)
    ((nunatak.proof.First nunatak.field.Gf256 Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, fine))
  | some n =>
    if fine
    then
      let c ← prove.coin pid prover chain1 n
      let (r, v1, stream1) ←
        nunatak.proof.First.level nunatak.field.Gf256.Insts.NunatakFieldFieldU8
          v c stream
      let fine1 ← core.result.Result.is_ok r
      ok (cont (iter1, v1, stream1, fine1))
    else ok (cont (iter1, v, stream, false))

/-- [ogive::prove::first]: loop 0:
    Source: 'ogive/src/prove.rs' -/
@[rust_loop]
def _root_.ogive.prove.first_loop
  (iter : core.ops.range.Range Std.Usize) (pid : Array Std.U8 64#usize)
  (prover : Std.U16) (chain1 : Slice Std.U8)
  (v : nunatak.proof.First nunatak.field.Gf256 Std.U8)
  (stream : mldsa.keccak.Stream) (fine : Bool) :
  Result ((nunatak.proof.First nunatak.field.Gf256 Std.U8) × Bool)
  := do
  loop
    (fun (iter1, v1, stream1, fine1) => prove.first_loop.body pid prover chain1
      iter1 v1 stream1 fine1)
    (iter, v, stream, fine)

/-- [ogive::prove::first]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.first
  (w : wires.Wires) (link1 : link.Link) (pid : Array Std.U8 64#usize)
  (prover : Std.U16) (chain1 : Slice Std.U8) :
  Result (core.result.Result (wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s ← wires.Wires.shape w
  let w1 ← wires.Wires.factors w 0#usize 0#usize
  let s1 := alloc.vec.Vec.deref w1
  let w2 ← wires.Wires.rests w 0#usize
  let s2 := alloc.vec.Vec.deref w2
  let r ←
    nunatak.proof.First.new nunatak.field.Gf256.Insts.NunatakFieldFieldU8 s s1
      s2
  let r1 ← prove.passed r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let stream ← prove.with_first link1 prover
    let (v, fine) ←
      prove.first_loop { start := 0#usize, «end» := nunatak.params.LEVELS } pid
        prover chain1 val stream true
    if fine
    then
      let last ← prove.point pid prover chain1 nunatak.params.LEVELS
      let r2 ←
        nunatak.proof.First.finish
          nunatak.field.Gf256.Insts.NunatakFieldFieldU8 v last
      let r3 ← prove.passed r2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let w3 ← prove.pair_bytes val1 last
        ok (core.result.Result.Ok w3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
    else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [ogive::prove::element]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.element
  (b : Slice Std.U8) («at» : Std.Usize) : Result nunatak.field.Gf256 := do
  let i ← «at» + 32#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := «at», «end» := i }
  let o ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s
  match o with
  | none => nunatak.field.Gf256.Insts.NunatakFieldFieldU8.zero
  | some x => ok x

/-- [ogive::prove::accepts]:
    Source: 'ogive/src/prove.rs' -/
def _root_.ogive.prove.accepts
  (first : Slice Std.U8) (second : Slice Std.U8) : Result Bool := do
  let g ← prove.element first 0#usize
  let g1 ← prove.element second 0#usize
  let g2 ← prove.element first 32#usize
  let g3 ← prove.element second 32#usize
  let test ←
    nunatak.proof.accept nunatak.field.Gf256.Insts.NunatakFieldFieldU8 g g1 g2
      g3
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) first
      { start := 64#usize }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) second
      { start := 64#usize }
  let b ← wipe.same s s1
  let b1 ← core.result.Result.is_ok test
  ok (b && b1)

end ogive
