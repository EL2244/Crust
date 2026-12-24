-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.CoreSrcSliceCmp
import Rust.Pingo.Funs.Field
import Rust.Pingo.Funs.Hash
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Tree
import Rust.Pingo.Funs.Wire
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::names::RESPONSE]
    Source: 'glaze/shared/src/names.rs' -/
@[global_simps, irreducible]
def _root_.pingo.names.RESPONSE : Result Std.Usize := do
  let i ← 5#usize * 256#usize
  let i1 ← i * 23#usize
  i1 / 8#usize

/-- [pingo::names::slot]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.slot
  (row : params.Row) (turn : Std.Usize) (place : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i ← place + row.t
  let i1 ← i - turn
  let s ← i1 % row.t
  if s < row.active
  then ok (some s)
  else ok none

/-- [pingo::names::challenge]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.challenge_loop.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← mldsa.ring.centre i1
    let i3 ← lift (IScalar.cast .I64 i2)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [pingo::names::challenge]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.challenge_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => names.challenge_loop.body c iter1 out1)
    (iter, out)

/-- [pingo::names::challenge]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.challenge
  (hash1 : Slice Std.U8) :
  Result ((Array Std.U32 256#usize) × (Array Std.I64 256#usize))
  := do
  let s ← glaze.params.Format.set params.FORMAT
  let c ← mldsa.sample.challenge s hash1
  let out := Array.repeat 256#usize 0#i64
  let out1 ←
    names.challenge_loop { start := 0#usize, «end» := 256#usize } c out
  ok (c, out1)

/-- [pingo::names::lock]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.lock
  (vw : Array Std.U8 64#usize) (keeper : Std.Usize) (key1 : field.Fe) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice vw)
  let a ← hash.number keeper
  let s1 ← lift (Array.to_slice a)
  let a1 ← field.Fe.encode key1
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.xof (Rust.toStr "pingo/lock") s3

/-- [pingo::names::shift]: loop body 2:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.shift_loop0_loop0_loop0.body
  (bytes : Array Std.U8 2560#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) (y : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some j =>
    let i1 ← 10#usize * i
    let i2 ← i1 + j
    let i3 ← Array.index_usize bytes i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← 8#usize * j
    let i6 ← i4 <<< i5
    let x1 ← lift (x ||| i6)
    let i7 ← 10#usize * i
    let i8 ← i7 + 5#usize
    let i9 ← i8 + j
    let i10 ← Array.index_usize bytes i9
    let i11 ← lift (UScalar.cast .U64 i10)
    let i12 ← 8#usize * j
    let i13 ← i11 <<< i12
    let y1 ← lift (y ||| i13)
    ok (cont (iter1, x1, y1))

/-- [pingo::names::shift]: loop 2:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.shift_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 2560#usize)
  (i : Std.Usize) (x : Std.U64) (y : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, x1, y1) => names.shift_loop0_loop0_loop0.body bytes i iter1 x1
      y1)
    (iter, x, y)

/-- [pingo::names::shift]: loop body 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.shift_loop0_loop0.body
  (up : Bool) (high : Std.U32) (bytes : Array Std.U8 2560#usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let (x, y) ←
      names.shift_loop0_loop0_loop0 { start := 0#usize, «end» := 5#usize }
        bytes i 0#u64 0#u64
    let i1 ← mldsa.ring.reduce y
    let i2 ← mldsa.ring.mul i1 high
    let i3 ← mldsa.ring.reduce x
    let m ← mldsa.ring.add i2 i3
    let i4 ←
      if up
      then
        do
        let a ← Slice.index_usize z l
        let i5 ← Array.index_usize a i
        mldsa.ring.add i5 m
      else
        do
        let a ← Slice.index_usize z l
        let i5 ← Array.index_usize a i
        mldsa.ring.sub i5 m
    let (a, index_mut_back) ← Slice.index_mut_usize z l
    let a1 ← Array.update a i i4
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [pingo::names::shift]: loop 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.shift_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) (high : Std.U32)
  (bytes : Array Std.U8 2560#usize) (l : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => names.shift_loop0_loop0.body up high bytes l iter1 z1)
    (iter, z)

/-- [pingo::names::shift]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.shift_loop0.body
  (up : Bool) (high : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (z : Slice (Array Std.U32 256#usize))
  (bytes : Array Std.U8 2560#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice (Array Std.U32 256#usize)) × (Array Std.U8 2560#usize))
    (mldsa.keccak.Stream × (Slice (Array Std.U32 256#usize)) × (Array Std.U8
    2560#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, z, bytes))
  | some l =>
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let bytes1 := to_slice_mut_back s3
    let z1 ←
      names.shift_loop0_loop0 { start := 0#usize, «end» := 256#usize } up z
        high bytes1 l
    ok (cont (iter1, s2, z1, bytes1))

/-- [pingo::names::shift]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.shift_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) (high : Std.U32)
  (bytes : Array Std.U8 2560#usize) :
  Result (mldsa.keccak.Stream × (Slice (Array Std.U32 256#usize)) × (Array
    Std.U8 2560#usize))
  := do
  loop
    (fun (iter1, s1, z1, bytes1) => names.shift_loop0.body up high iter1 s1 z1
      bytes1)
    (iter, s, z, bytes)

/-- [pingo::names::shift]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.shift
  (s : mldsa.keccak.Stream) (up : Bool) (z : Slice (Array Std.U32 256#usize)) :
  Result (mldsa.keccak.Stream × (Slice (Array Std.U32 256#usize)))
  := do
  let i ← 1#u64 <<< 40#i32
  let high ← mldsa.ring.reduce i
  let bytes := Array.repeat 2560#usize 0#u8
  let i1 := Slice.len z
  let (s1, z1, bytes1) ←
    names.shift_loop0 { start := 0#usize, «end» := i1 } s up z high bytes
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s1, z1)

/-- [pingo::names::CELLS]
    Source: 'glaze/shared/src/names.rs' -/
@[global_simps, irreducible]
def _root_.pingo.names.CELLS : Result Std.Usize := 6#usize * 256#usize

/-- [pingo::names::CELL_BYTES]
    Source: 'glaze/shared/src/names.rs' -/
@[global_simps, irreducible]
def _root_.pingo.names.CELL_BYTES : Result Std.Usize := do
  let i ← names.CELLS
  let i1 ← i * 10#usize
  i1 / 8#usize

/-- [pingo::names::SD]
    Source: 'glaze/shared/src/names.rs' -/
@[global_simps, irreducible] def _root_.pingo.names.SD : Std.Usize := 48#usize

/-- [pingo::names::HASH]
    Source: 'glaze/shared/src/names.rs' -/
@[global_simps, irreducible] def _root_.pingo.names.HASH : Std.Usize := 48#usize

/-- [pingo::names::KAPPA_SIZES]
    Source: 'glaze/shared/src/names.rs' -/
@[global_simps, irreducible]
def _root_.pingo.names.KAPPA_SIZES : Array Std.U8 128#usize :=
  Array.repeat 128#usize params.KAPPA_SIZE

/-- [pingo::names::turns]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.turns
  (row : params.Row) (layout : engine.Layout) : Result Std.Usize := do
  let i ← params.Row.turns row
  if layout.blocks < i
  then ok layout.blocks
  else params.Row.turns row

/-- [pingo::names::request]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.request_loop.body
  (set : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Slice.index_usize set p
    let a ← hash.number i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::names::request]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.request_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => names.request_loop.body set iter1 out1)
    (iter, out)

/-- [pingo::names::request]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.request
  (set : Slice Std.Usize) (layout : engine.Layout) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len set
  let i1 ← 2#usize * i
  let i2 ← i1 + 4#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len set
  let out1 ← names.request_loop { start := 0#usize, «end» := i3 } set out
  let a ← hash.number layout.blocks
  let s ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let a1 ← hash.number layout.attempts
  let s1 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1

/-- [pingo::names::pool]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.pool
  (kid : Array Std.U8 64#usize) (request : Slice Std.U8) (list : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, request, list ]))
  hash.digest (Rust.toStr "pingo/pool") s1

/-- [pingo::names::input]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.input_loop.body
  (numbers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let a ← hash.number i1
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::names::input]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.input_loop
  (iter : core.ops.range.Range Std.Usize) (numbers : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => names.input_loop.body numbers iter1 out1)
    (iter, out)

/-- [pingo::names::input]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.input
  (digest : Array Std.U8 64#usize) (numbers : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice digest)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := Slice.len numbers
  names.input_loop { start := 0#usize, «end» := i } numbers out

/-- [pingo::names::kappa_len]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.kappa_len (d : params.Derived) : Result Std.Usize := do
  let s ← lift (Array.to_slice names.KAPPA_SIZES)
  wire.masked_len s d.extra

/-- [pingo::names::roots_len]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.roots_len_loop0.body
  (r : params.Row) (i : Std.I64) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16)
  (i4 : Std.I128) (i5 : Std.I128) (i6 : Std.U32) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some turn =>
    let o1 ← names.slot r turn place
    let b := core.option.Option.is_some o1
    let i7 ←
      if b
      then
        names.kappa_len
          {
            row := r,
            b := i,
            low := i1,
            high := i2,
            far := i3,
            half := i4,
            tolerance := i5,
            extra := i6
          }
      else ok 0#usize
    let out1 ← out + i7
    ok (cont (iter1, out1))

/-- [pingo::names::roots_len]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.roots_len_loop0
  (iter : core.ops.range.Range Std.Usize) (r : params.Row) (i : Std.I64)
  (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.I128) (i5 : Std.I128)
  (i6 : Std.U32) (place : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => names.roots_len_loop0.body r i i1 i2 i3 i4 i5 i6
      place iter1 out1)
    (iter, out)

/-- [pingo::names::roots_len]: loop body 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.roots_len_loop1.body
  (r : params.Row) (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← params.Row.turns r
    let i1 ← b % i
    let o1 ← names.slot r i1 place
    let b1 := core.option.Option.is_some o1
    let i2 ← if b1
             then ok 64#usize
             else ok 0#usize
    let out1 ← out + i2
    ok (cont (iter1, out1))

/-- [pingo::names::roots_len]: loop 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.roots_len_loop1
  (iter : core.ops.range.Range Std.Usize) (r : params.Row) (place : Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => names.roots_len_loop1.body r place iter1 out1)
    (iter, out)

/-- [pingo::names::roots_len]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.roots_len
  (d : params.Derived) (layout : engine.Layout) (place : Std.Usize) :
  Result Std.Usize
  := do
  let i ← names.turns d.row layout
  let out ←
    names.roots_len_loop0 { start := 0#usize, «end» := i } d.row d.b 
      d.low d.high d.far d.half d.tolerance d.extra place 0#usize
  names.roots_len_loop1 { start := 0#usize, «end» := layout.blocks } 
    d.row place out

/-- [pingo::names::read_tops]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.read_tops_loop.body
  (d : params.Derived) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : wire.Reader)
  (roots : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((core.result.Result
    (alloc.vec.Vec (Array Std.U8 64#usize)) Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok roots, r))
  | some b =>
    let i ← params.Row.turns d.row
    let i1 ← b % i
    let o1 ← names.slot d.row i1 place
    match o1 with
    | none =>
      let val := Array.repeat 64#usize 0#u8
      let roots1 ← alloc.vec.Vec.push roots val
      ok (cont (iter1, r, roots1))
    | some _ =>
      let (r1, r2) ← wire.Reader.array 64#usize r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let roots1 ← alloc.vec.Vec.push roots val
        ok (cont (iter1, r2, roots1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (Array Std.U8 64#usize)) (core.convert.FromSame
            Abort) residual
        ok (done (r3, r2))

/-- [pingo::names::read_tops]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.read_tops_loop
  (iter : core.ops.range.Range Std.Usize) (d : params.Derived)
  (place : Std.Usize) (r : wire.Reader)
  (roots : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize)) Abort) ×
    wire.Reader)
  := do
  loop
    (fun (iter1, r1, roots1) => names.read_tops_loop.body d place iter1 r1
      roots1)
    (iter, r, roots)

/-- [pingo::names::read_tops]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.read_tops
  (d : params.Derived) (layout : engine.Layout) (place : Std.Usize)
  (r : wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize)) Abort) ×
    wire.Reader)
  := do
  let roots :=
    alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) layout.blocks
  names.read_tops_loop { start := 0#usize, «end» := layout.blocks } d place r
    roots

/-- [pingo::names::read_kappa]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.read_kappa_loop.body
  (r : params.Row) (i : Std.I64) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16)
  (i4 : Std.I128) (i5 : Std.I128) (i6 : Std.U32) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r1 : wire.Reader)
  (kappa : alloc.vec.Vec (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.I128))) ((core.result.Result
    (alloc.vec.Vec (alloc.vec.Vec Std.I128)) Abort) × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok kappa, r1))
  | some turn =>
    let o1 ← names.slot r turn place
    match o1 with
    | none =>
      let kappa1 ← alloc.vec.Vec.push kappa (alloc.vec.Vec.new Std.I128)
      ok (cont (iter1, r1, kappa1))
    | some _ =>
      let i7 ←
        names.kappa_len
          {
            row := r,
            b := i,
            low := i1,
            high := i2,
            far := i3,
            half := i4,
            tolerance := i5,
            extra := i6
          }
      let (r2, r3) ← wire.Reader.take r1 i7
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← lift (Array.to_slice names.KAPPA_SIZES)
        let r4 ← wire.unpack_masked val s i6
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let kappa1 ← alloc.vec.Vec.push kappa val1
          ok (cont (iter1, r3, kappa1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.I128)) (core.convert.FromSame
              Abort) residual
          ok (done (r5, r3))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.I128)) (core.convert.FromSame
            Abort) residual
        ok (done (r4, r3))

/-- [pingo::names::read_kappa]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.read_kappa_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row) (i : Std.I64)
  (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.I128) (i5 : Std.I128)
  (i6 : Std.U32) (place : Std.Usize) (r1 : wire.Reader)
  (kappa : alloc.vec.Vec (alloc.vec.Vec Std.I128)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.I128)) Abort) ×
    wire.Reader)
  := do
  loop
    (fun (iter1, r2, kappa1) => names.read_kappa_loop.body r i i1 i2 i3 i4 i5
      i6 place iter1 r2 kappa1)
    (iter, r1, kappa)

/-- [pingo::names::read_kappa]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.read_kappa
  (d : params.Derived) (layout : engine.Layout) (place : Std.Usize)
  (r : wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.I128)) Abort) ×
    wire.Reader)
  := do
  let i ← names.turns d.row layout
  names.read_kappa_loop { start := 0#usize, «end» := i } d.row d.b d.low 
    d.high d.far d.half d.tolerance d.extra place r (alloc.vec.Vec.new
    (alloc.vec.Vec Std.I128))

/-- [pingo::names::read_roots]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.read_roots
  (d : params.Derived) (layout : engine.Layout) (place : Std.Usize)
  (bytes : Slice Std.U8) :
  Result (core.result.Result names.Roots Abort)
  := do
  let r ← wire.Reader.new bytes
  let (r1, r2) ← names.read_kappa d layout place r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← names.read_tops d layout place r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok { kappa := val, roots := val1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          names.Roots (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        names.Roots (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      names.Roots (core.convert.FromSame Abort) residual

/-- [pingo::names::list]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.list
  (pid : Array Std.U8 64#usize) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice pid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let s2 ← hash.xof_two (Rust.toStr "pingo/list") s1 messages
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (to_slice_mut_back s4)

/-- [pingo::names::turn]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.turn_loop.body
  (v : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (masked : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masked)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v k
    let a ← lift (core.num.U16.to_le_bytes i)
    let s ← lift (Array.to_slice a)
    let masked1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 masked s
    ok (cont (iter1, masked1))

/-- [pingo::names::turn]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.turn_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (masked : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, masked1) => names.turn_loop.body v iter1 masked1)
    (iter, masked)

/-- [pingo::names::turn]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.turn
  (lst : Array Std.U8 64#usize) (coins : engine.Coins)
  (coefficients : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i := alloc.vec.Vec.len coins.masked
  let i1 ← 2#usize * i
  let masked := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len coins.masked
  let masked1 ←
    names.turn_loop { start := 0#usize, «end» := i2 } coins.masked masked
  let s ← lift (Array.to_slice lst)
  let s1 ← lift (Array.to_slice coins.digest)
  let s2 := alloc.vec.Vec.deref masked1
  let s3 ←
    lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, coefficients ]))
  hash.digest (Rust.toStr "pingo/turn") s3

/-- [pingo::names::leaf]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.leaf_loop.body
  (masked : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← Slice.index_usize masked i
    let a ← lift (core.num.I128.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let values1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 values s
    ok (cont (iter1, values1))

/-- [pingo::names::leaf]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.leaf_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice Std.I128)
  (values : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, values1) => names.leaf_loop.body masked iter1 values1)
    (iter, values)

/-- [pingo::names::leaf]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.leaf
  («name» : Slice Std.U8) (k : Std.Usize) (salt : Array Std.U8 32#usize)
  (masked : Slice Std.I128) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len masked
  let i1 ← 16#usize * i
  let values := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len masked
  let values1 ← names.leaf_loop { start := 0#usize, «end» := i2 } masked values
  let a ← hash.number k
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice salt)
  let s2 := alloc.vec.Vec.deref values1
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ «name», s, s1, s2 ]))
  let out ← hash.digest (Rust.toStr "pingo/leaf") s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) values1
  ok out

/-- [pingo::names::commit]: loop body 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.commit_loop0_loop0.body
  (bytes : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some j =>
    let i1 ← 5#usize * i
    let i2 ← i1 + j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
        i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← 8#usize * j
    let i6 ← i4 <<< i5
    let word1 ← lift (word ||| i6)
    ok (cont (iter1, word1))

/-- [pingo::names::commit]: loop 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => names.commit_loop0_loop0.body bytes i iter1 word1)
    (iter, word)

/-- [pingo::names::commit]: loop body 2:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.commit_loop0_loop1.body
  (word : Std.U64) (iter : core.ops.range.Range Std.I32)
  (pad : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done pad)
  | some j =>
    let i ← 10#i32 * j
    let i1 ← word >>> i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← lift (i2 &&& 1023#u32)
    let pad1 ← alloc.vec.Vec.push pad i3
    ok (cont (iter1, pad1))

/-- [pingo::names::commit]: loop 2:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.commit_loop0_loop1
  (iter : core.ops.range.Range Std.I32) (pad : alloc.vec.Vec Std.U32)
  (word : Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pad1) => names.commit_loop0_loop1.body word iter1 pad1)
    (iter, pad)

/-- [pingo::names::commit]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.commit_loop0.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pad : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad)
  | some i =>
    let word ←
      names.commit_loop0_loop0 { start := 0#usize, «end» := 5#usize } bytes i
        0#u64
    let pad1 ←
      names.commit_loop0_loop1 { start := 0#i32, «end» := 4#i32 } pad word
    ok (cont (iter1, pad1))

/-- [pingo::names::commit]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (pad : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pad1) => names.commit_loop0.body bytes iter1 pad1)
    (iter, pad)

/-- [pingo::names::commit]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.commit
  («name» : Slice Std.U8) (sd : Array Std.U8 48#usize) (attempts : Std.Usize) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U32))
  := do
  let s ← lift (Array.to_slice sd)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ «name», s ]))
  let s2 ← hash.xof (Rust.toStr "pingo/commit") s1
  let cm := Array.repeat 64#usize 0#u8
  let i ← names.CELL_BYTES
  let i1 ← attempts * i
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut cm)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s2 s3
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (_, s7) ← mldsa.keccak.Stream.squeeze s4 s6
  let i2 ← names.CELLS
  let i3 ← attempts * i2
  let pad := alloc.vec.Vec.with_capacity Std.U32 i3
  let bytes1 := deref_mut_back s7
  let i4 := alloc.vec.Vec.len bytes1
  let i5 ← i4 / 5#usize
  let cm1 := to_slice_mut_back s5
  let pad1 ← names.commit_loop0 { start := 0#usize, «end» := i5 } bytes1 pad
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (cm1, pad1)

/-- [pingo::names::sum]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.sum
  (pid : Array Std.U8 64#usize) (b : Std.Usize) (padded : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice pid)
  let a ← hash.number b
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, padded ]))
  hash.digest (Rust.toStr "pingo/sum") s2

/-- [pingo::names::content]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.content
  (tr : Array Std.U8 64#usize) (b : Std.Usize) (mu : Array Std.U8 64#usize)
  (cms : Slice Std.U8) (sum : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice tr)
  let a ← hash.number b
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice mu)
  let s3 ← lift (Array.to_slice sum)
  let s4 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, cms, s3 ]))
  hash.digest (Rust.toStr "pingo/content") s4

/-- [pingo::names::cover]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.cover_loop.body
  (c : Array Std.U8 48#usize) (iter : core.ops.range.Range Std.Usize)
  (sd : Array Std.U8 48#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    48#usize)) (Array Std.U8 48#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sd)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← Array.index_usize sd i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update sd i i3
    ok (cont (iter1, a))

/-- [pingo::names::cover]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.cover_loop
  (iter : core.ops.range.Range Std.Usize) (sd : Array Std.U8 48#usize)
  (c : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  loop
    (fun (iter1, sd1) => names.cover_loop.body c iter1 sd1)
    (iter, sd)

/-- [pingo::names::cover]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.cover
  (ct1 : Array Std.U8 64#usize) (idle : Std.Usize) (keeper : Std.Usize)
  (gate : Slice Std.U8) (sd : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let s ← lift (Array.to_slice ct1)
  let a ← hash.number idle
  let s1 ← lift (Array.to_slice a)
  let a1 ← hash.number keeper
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, gate ]))
  let c ← hash.bytes 48#usize (Rust.toStr "pingo/cover") s3
  names.cover_loop { start := 0#usize, «end» := names.SD } sd c

/-- [pingo::names::open]: loop body 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.open_loop0_loop0.body
  (cells : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cells
        x
    let i1 ← x / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) out i1
    let i2 ← x % 256#usize
    let i3 ← lift (UScalar.cast .U16 i)
    let a1 ← Array.update a i2 i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [pingo::names::open]: loop 1:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.open_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cells : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, out1) => names.open_loop0_loop0.body cells iter1 out1)
    (iter, out)

/-- [pingo::names::open]: loop body 2:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.open_loop0_loop1.body
  (pad : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cells
        x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad x
    let i2 ← lift (core.num.U32.wrapping_sub i i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        cells x
    let i3 ← lift (i2 &&& 1023#u32)
    let cells1 := index_mut_back i3
    ok (cont (iter1, cells1))

/-- [pingo::names::open]: loop 2:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.open_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (cells : alloc.vec.Vec Std.U32)
  (pad : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, cells1) => names.open_loop0_loop1.body pad iter1 cells1)
    (iter, cells)

/-- [pingo::names::open]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.open_loop0.body
  (pid : Array Std.U8 64#usize) (b : Std.Usize) (parties : Slice Std.Usize)
  (cms : Slice Std.U8) (sds : Slice (Array Std.U8 48#usize))
  (attempts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (core.result.Result (alloc.vec.Vec (Array Std.U16 256#usize))
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let a := Array.repeat 256#usize 0#u16
    let i := alloc.vec.Vec.len cells
    let i1 ← i / 256#usize
    let out ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16)
        a i1
    let i2 := alloc.vec.Vec.len cells
    let out1 ←
      names.open_loop0_loop0 { start := 0#usize, «end» := i2 } cells out
    ok (done (core.result.Result.Ok out1))
  | some a =>
    let i ← Slice.index_usize parties a
    let s ← lift (Array.to_slice (Array.make 2#usize [ b, i ]))
    let v ← names.input pid s
    let s1 := alloc.vec.Vec.deref v
    let a1 ← Slice.index_usize sds a
    let (cm, pad) ← names.commit s1 a1 attempts
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) cm ()
    let i1 ← 64#usize * a
    let i2 ← 64#usize * a
    let i3 ← i2 + 64#usize
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) cms { start := i1, «end» := i3 }
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s2 s3
    if b1
    then ok (done (core.result.Result.Err Abort.Test))
    else
      let i4 := alloc.vec.Vec.len cells
      let cells1 ←
        names.open_loop0_loop1 { start := 0#usize, «end» := i4 } cells pad
      ok (cont (iter1, cells1))

/-- [pingo::names::open]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.open_loop0
  (iter : core.ops.range.Range Std.Usize) (pid : Array Std.U8 64#usize)
  (b : Std.Usize) (parties : Slice Std.Usize) (cms : Slice Std.U8)
  (sds : Slice (Array Std.U8 48#usize)) (attempts : Std.Usize)
  (cells : alloc.vec.Vec Std.U32) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U16 256#usize)) Abort)
  := do
  loop
    (fun (iter1, cells1) => names.open_loop0.body pid b parties cms sds
      attempts iter1 cells1)
    (iter, cells)

/-- [pingo::names::open]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.open
  (pid : Array Std.U8 64#usize) (b : Std.Usize) (parties : Slice Std.Usize)
  (cms : Slice Std.U8) (padded : Slice Std.U8)
  (sds : Slice (Array Std.U8 48#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U16 256#usize)) Abort)
  := do
  let i := Slice.len padded
  let i1 ← names.CELL_BYTES
  let attempts ← i / i1
  let i2 ← names.CELLS
  let i3 ← attempts * i2
  let r ← wire.unpack padded 10#u32 i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i4 := Slice.len parties
    names.open_loop0 { start := 0#usize, «end» := i4 } pid b parties cms sds
      attempts val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U16 256#usize)) (core.convert.FromSame Abort)
      residual

/-- [pingo::names::passes]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.passes_loop.body
  (scores : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (v : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let i ← Slice.index_usize scores a
    let i1 ← lift (UScalar.cast .U32 i)
    let v1 ← v + i1
    ok (cont (iter1, v1))

/-- [pingo::names::passes]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.passes_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice Std.U16)
  (v : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, v1) => names.passes_loop.body scores iter1 v1)
    (iter, v)

/-- [pingo::names::passes]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.passes
  (d : params.Derived) (coin1 : Std.U16) (scores : Slice Std.U16) :
  Result Bool
  := do
  let v ← lift (UScalar.cast .U32 coin1)
  let i := Slice.len scores
  let v1 ← names.passes_loop { start := 0#usize, «end» := i } scores v
  params.Derived.in_window d v1

/-- [pingo::names::proof_len]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.proof_len
  (d : params.Derived) (layout : engine.Layout) : Result Std.Usize := do
  let i ← tree.depth layout.attempts
  let i1 ← 64#usize * i
  let i2 ← 32#usize + i1
  let a ← params.SIZES
  let s ← lift (Array.to_slice a)
  let i3 ← wire.masked_len s d.extra
  let i4 ← i2 + i3
  let i5 ← 32#usize * params.FOLD
  i4 + i5

/-- [pingo::names::statement]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.statement
  («name» : Slice Std.U8) (ct1 : Array Std.U8 64#usize) (k : Std.Usize)
  (hash1 : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 «name»
  let s ← lift (Array.to_slice ct1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a ← hash.number k
  let s1 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 hash1

/-- [pingo::names::view]: loop body 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop_body]
def _root_.pingo.names.view_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some _ =>
    let (f, s1) ← hash.field s
    let weights1 ← alloc.vec.Vec.push weights f
    ok (cont (iter1, s1, weights1))

/-- [pingo::names::view]: loop 0:
    Source: 'glaze/shared/src/names.rs' -/
@[rust_loop]
def _root_.pingo.names.view_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, s1, weights1) => names.view_loop.body iter1 s1 weights1)
    (iter, s, weights)

/-- [pingo::names::view]:
    Source: 'glaze/shared/src/names.rs' -/
def _root_.pingo.names.view
  (ct1 : Array Std.U8 64#usize) (call : Slice Std.U8)
  (proofs : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec field.Fe))
  := do
  let s ← lift (Array.to_slice ct1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, call ]))
  let s2 ← hash.xof_two (Rust.toStr "pingo/view") s1 proofs
  let vw := Array.repeat 64#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut vw)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s2 s3
  let i := Slice.len proofs
  let weights := alloc.vec.Vec.with_capacity field.Fe i
  let i1 := Slice.len proofs
  let vw1 := to_slice_mut_back s5
  let weights1 ← names.view_loop { start := 0#usize, «end» := i1 } s4 weights
  ok (vw1, weights1)

end pingo
