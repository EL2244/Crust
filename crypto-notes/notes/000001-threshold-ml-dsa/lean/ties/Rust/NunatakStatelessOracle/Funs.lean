-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessOracle.Types
import Rust.NunatakStatelessOracle.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless_oracle

variable [X : Ext]

/-- [nunatak_stateless::code::number]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless_oracle.code.number
  (out : alloc.vec.Vec Std.U8) (x : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U32.to_le_bytes x)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [nunatak_stateless::code::fixed]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless_oracle.code.fixed
  (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out data

/-- [nunatak_stateless::code::string]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless_oracle.code.string
  (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len data
  let i1 ← lift (UScalar.cast .U64 i)
  let a ← lift (core.num.U64.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 data

/-- [nunatak_stateless::oracle::RULES]
    Source: 'nunatak-stateless/src/oracle.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.oracle.RULES : Std.U32 := 1#u32

/-- [nunatak_stateless::oracle::prf_at]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.prf_at
  (rules : Std.U32) (key : Array Std.U8 32#usize) (purpose : Slice Std.U8)
  (input : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice key)
  let s1 ←
    lift (Array.to_slice
      (Array.make 21#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 45#u8, 115#u8,
        116#u8, 97#u8, 116#u8, 101#u8, 108#u8, 101#u8, 115#u8, 115#u8, 47#u8,
        112#u8, 114#u8, 102#u8
        ]))
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let a ← lift (core.num.U32.to_le_bytes rules)
  let s2 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s2
  let x2 ← mldsa.keccak.Xof.absorb_string x1 purpose
  let x3 ← mldsa.keccak.Xof.absorb_string x2 input
  mldsa.keccak.Xof.finish_kmac_xof x3

/-- [nunatak_stateless::oracle::prf]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.prf
  (key : Array Std.U8 32#usize) (purpose : Slice Std.U8) (input : Slice Std.U8)
  :
  Result mldsa.keccak.Stream
  := do
  oracle.prf_at oracle.RULES key purpose input

/-- [nunatak_stateless::oracle::derive]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.derive
  (key : Array Std.U8 32#usize) (purpose : Slice Std.U8) (input : Slice Std.U8)
  :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← oracle.prf key purpose input
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [nunatak_stateless::oracle::view_at]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.view_at
  (rules : Std.U32) (purpose : Slice Std.U8) (input : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 45#u8, 115#u8,
        116#u8, 97#u8, 116#u8, 101#u8, 108#u8, 101#u8, 115#u8, 115#u8, 47#u8,
        118#u8, 105#u8, 101#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let a ← lift (core.num.U32.to_le_bytes rules)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s1
  let x2 ← mldsa.keccak.Xof.absorb_string x1 purpose
  let x3 ← mldsa.keccak.Xof.absorb_string x2 input
  mldsa.keccak.Xof.digest64 x3

/-- [nunatak_stateless::oracle::view]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.view
  (purpose : Slice Std.U8) (input : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  oracle.view_at oracle.RULES purpose input

/-- [nunatak_stateless::oracle::coin_stream]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.coin_stream
  (chain : Array Std.U8 64#usize) : Result mldsa.keccak.Stream := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 45#u8, 115#u8,
        116#u8, 97#u8, 116#u8, 101#u8, 108#u8, 101#u8, 115#u8, 115#u8, 47#u8,
        99#u8, 111#u8, 105#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice chain)
  let x1 ← mldsa.keccak.Xof.absorb x s1
  mldsa.keccak.Xof.finish x1

/-- [nunatak_stateless::oracle::mac]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.mac
  (key : Array Std.U8 32#usize) (purpose : Slice Std.U8) (input : Slice Std.U8)
  :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice key)
  let s1 ←
    lift (Array.to_slice
      (Array.make 21#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 45#u8, 115#u8,
        116#u8, 97#u8, 116#u8, 101#u8, 108#u8, 101#u8, 115#u8, 115#u8, 47#u8,
        109#u8, 97#u8, 99#u8
        ]))
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let a ← lift (core.num.U32.to_le_bytes oracle.RULES)
  let s2 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s2
  let x2 ← mldsa.keccak.Xof.absorb_string x1 purpose
  let x3 ← mldsa.keccak.Xof.absorb_string x2 input
  let out := Array.repeat 32#usize 0#u8
  let s3 ← mldsa.keccak.Xof.finish_kmac_xof x3
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  ok (to_slice_mut_back s5)

/-- [nunatak_stateless::params::NONCE_LEN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.params.NONCE_LEN : Std.Usize := 1280#usize

/-- [nunatak_stateless::oracle::small]: loop body 0:
    Source: 'nunatak-stateless/src/oracle.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless_oracle.oracle.small_loop.body
  (mask : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (stream : mldsa.keccak.Stream) (out : Slice Std.U8)
  (b : Array Std.U8 1#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8) × (Array Std.U8 1#usize)) (mldsa.keccak.Stream × (Slice
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, out))
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b1 := to_slice_mut_back s1
    let i1 ← Array.index_usize b1 0#usize
    let i2 ← lift (i1 &&& mask)
    let s2 ← Slice.update out i i2
    ok (cont (iter1, stream1, s2, b1))

/-- [nunatak_stateless::oracle::small]: loop 0:
    Source: 'nunatak-stateless/src/oracle.rs' -/
@[rust_loop]
def _root_.nunatak_stateless_oracle.oracle.small_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Slice Std.U8) (mask : Std.U8) (b : Array Std.U8 1#usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, stream1, out1, b1) => oracle.small_loop.body mask iter1
      stream1 out1 b1)
    (iter, stream, out, b)

/-- [nunatak_stateless::oracle::small]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.small
  (stream : mldsa.keccak.Stream) (bits : Std.U32) (out : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let i ← 1#u32 <<< bits
  let i1 ← i - 1#u32
  let mask ← lift (UScalar.cast .U8 i1)
  let b := Array.repeat 1#usize 0#u8
  let i2 := Slice.len out
  oracle.small_loop { start := 0#usize, «end» := i2 } stream out mask b

/-- [nunatak_stateless::oracle::nonce_piece]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.nonce_piece
  (key : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (nu : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice kd)
  let label ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice mu)
  let label1 ← code.fixed label s1
  let label2 ← code.number label1 nu
  let s2 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let s3 := alloc.vec.Vec.deref label2
  let s4 ← oracle.prf key s2 s3
  let y ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let dither ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.NONCE_LEN
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut y)
  let (s6, s7) ← nunatak.hash.uniform s4 s5
  let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut dither)
  let (_, s9) ← oracle.small s6 3#u32 s8
  let y1 := deref_mut_back s7
  let dither1 := deref_mut_back1 s9
  ok (y1, dither1)

/-- [nunatak_stateless::params::MASK2_VALUES]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.params.MASK2_VALUES : Std.U32 := 18#u32

/-- [nunatak_stateless::params::MASK2_LOW]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.params.MASK2_LOW : Std.I32 := (-9)#i32

/-- [nunatak_stateless::params::MASK_VALUES]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.params.MASK_VALUES : Std.U32 := 252#u32

/-- [nunatak_stateless::params::MASK_LOW]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.params.MASK_LOW : Std.I32 := (-126)#i32

/-- [nunatak_stateless::params::COMMIT_LEN]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.params.COMMIT_LEN : Std.Usize := 1536#usize

/-- [nunatak_stateless::oracle::range]: loop body 0:
    Source: 'nunatak-stateless/src/oracle.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless_oracle.oracle.range_loop.body
  (low : Std.I32) (count : Std.U32) (mask : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.I32)) (mldsa.keccak.Stream × (Slice Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, out))
  | some i =>
    let (i1, stream1) ← nunatak.hash.below stream count mask
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← low + i2
    let s ← Slice.update out i i3
    ok (cont (iter1, stream1, s))

/-- [nunatak_stateless::oracle::range]: loop 0:
    Source: 'nunatak-stateless/src/oracle.rs' -/
@[rust_loop]
def _root_.nunatak_stateless_oracle.oracle.range_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (low : Std.I32) (count : Std.U32) (mask : Std.U32) (out : Slice Std.I32) :
  Result (mldsa.keccak.Stream × (Slice Std.I32))
  := do
  loop
    (fun (iter1, stream1, out1) => oracle.range_loop.body low count mask iter1
      stream1 out1)
    (iter, stream, out)

/-- [nunatak_stateless::oracle::range]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.range
  (stream : mldsa.keccak.Stream) (low : Std.I32) (count : Std.U32)
  (mask : Std.U32) (out : Slice Std.I32) :
  Result (mldsa.keccak.Stream × (Slice Std.I32))
  := do
  let i := Slice.len out
  oracle.range_loop { start := 0#usize, «end» := i } stream low count mask out

/-- [nunatak_stateless::oracle::attempt_piece]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.attempt_piece
  (key : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (nu : Std.U32) (a : Std.U32) :
  Result ((alloc.vec.Vec Std.I32) × (alloc.vec.Vec Std.I32) × (alloc.vec.Vec
    Std.U8))
  := do
  let s ← lift (Array.to_slice kd)
  let label ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice mu)
  let label1 ← code.fixed label s1
  let label2 ← code.number label1 nu
  let label3 ← code.number label2 a
  let s2 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        97#u8, 116#u8, 116#u8, 101#u8, 109#u8, 112#u8, 116#u8
        ]))
  let s3 := alloc.vec.Vec.deref label3
  let s4 ← oracle.prf key s2 s3
  let mask ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.NONCE_LEN
  let mask2 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.COMMIT_LEN
  let dither2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.COMMIT_LEN
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut mask)
  let (s6, s7) ← oracle.range s4 params.MASK_LOW params.MASK_VALUES 255#u32 s5
  let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut mask2)
  let (s9, s10) ←
    oracle.range s6 params.MASK2_LOW params.MASK2_VALUES 31#u32 s8
  let (s11, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut dither2)
  let (_, s12) ← oracle.small s9 4#u32 s11
  let mask1 := deref_mut_back s7
  let mask21 := deref_mut_back1 s10
  let dither21 := deref_mut_back2 s12
  ok (mask1, mask21, dither21)

/-- [nunatak_stateless::params::KEY_POLYS]
    Source: 'nunatak-stateless/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless_oracle.params.KEY_POLYS : Std.Usize := 11#usize

/-- [nunatak_stateless::oracle::lasting]: loop body 0:
    Source: 'nunatak-stateless/src/oracle.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless_oracle.oracle.lasting_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (masks : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32
    9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some _ =>
    let (a, s1) ← nunatak.tags.draw_mask s
    let masks1 ← alloc.vec.Vec.push masks a
    ok (cont (iter1, s1, masks1))

/-- [nunatak_stateless::oracle::lasting]: loop 0:
    Source: 'nunatak-stateless/src/oracle.rs' -/
@[rust_loop]
def _root_.nunatak_stateless_oracle.oracle.lasting_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (masks : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, s1, masks1) => oracle.lasting_loop.body iter1 s1 masks1)
    (iter, s, masks)

/-- [nunatak_stateless::oracle::lasting]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.lasting
  (key : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize) (rules : Std.U32)
  (w : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let s ← lift (Array.to_slice kd)
  let label ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let label1 ← code.number label w
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        116#u8, 97#u8, 103#u8, 45#u8, 107#u8, 101#u8, 121#u8
        ]))
  let s2 := alloc.vec.Vec.deref label1
  let s3 ← oracle.prf_at rules key s1 s2
  let i ← nunatak.tags.TAG_COLUMNS
  let i1 ← nunatak.params.TAG_ROWS * i
  let chi ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut chi)
  let (s5, s6) ← nunatak.hash.uniform s3 s4
  let i2 ← params.KEY_POLYS * 256#usize
  let masks := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i2
  let i3 ← params.KEY_POLYS * 256#usize
  let chi1 := deref_mut_back s6
  let masks1 ← oracle.lasting_loop { start := 0#usize, «end» := i3 } s5 masks
  ok (chi1, masks1)

/-- [nunatak_stateless::oracle::item_mask]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.item_mask
  (key : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (item : Slice Std.U8) (poly : Std.U32)
  (w : Std.U32) :
  Result (Array Std.U32 9#usize)
  := do
  let s ← lift (Array.to_slice kd)
  let label ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice mu)
  let label1 ← code.fixed label s1
  let label2 ← code.string label1 item
  let label3 ← code.number label2 poly
  let label4 ← code.number label3 w
  let s2 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        116#u8, 97#u8, 103#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let s3 := alloc.vec.Vec.deref label4
  let s4 ← oracle.prf key s2 s3
  let (a, _) ← nunatak.tags.draw_mask s4
  ok a

/-- [nunatak_stateless::oracle::coin_point]:
    Source: 'nunatak-stateless/src/oracle.rs' -/
def _root_.nunatak_stateless_oracle.oracle.coin_point
  (chain : Array Std.U8 64#usize) : Result (Array Std.U8 32#usize) := do
  let s ← oracle.coin_stream chain
  let (point, _) ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.coin s
  let out := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s2 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes point s1
  ok (to_slice_mut_back s2)

end nunatak_stateless_oracle
