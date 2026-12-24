-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.Encode
import Rust.Mldsa.Funs.Keccak
import Rust.Mldsa.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::hash::tr]:
    Source: 'common/mldsa/src/hash.rs' -/
def _root_.mldsa.hash.tr (pk : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let x ← keccak.Xof.shake256
  let x1 ← keccak.Xof.with x pk
  keccak.Xof.digest64 x1

/-- [mldsa::hash::mu_internal]:
    Source: 'common/mldsa/src/hash.rs' -/
def _root_.mldsa.hash.mu_internal
  (tr : Array Std.U8 64#usize) (formatted : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← keccak.Xof.shake256
  let s ← lift (Array.to_slice tr)
  let x1 ← keccak.Xof.with x s
  let x2 ← keccak.Xof.with x1 formatted
  keccak.Xof.digest64 x2

/-- [mldsa::hash::mu]:
    Source: 'common/mldsa/src/hash.rs' -/
def _root_.mldsa.hash.mu
  (tr : Array Std.U8 64#usize) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok none
  else
    let x ← keccak.Xof.shake256
    let s ← lift (Array.to_slice tr)
    let x1 ← keccak.Xof.with x s
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, i2 ]))
    let x2 ← keccak.Xof.with x1 s1
    let x3 ← keccak.Xof.with x2 ctx
    let x4 ← keccak.Xof.with x3 message
    let a ← keccak.Xof.digest64 x4
    ok (some a)

/-- [mldsa::hash::mu_hashed]:
    Source: 'common/mldsa/src/hash.rs' -/
def _root_.mldsa.hash.mu_hashed
  (tr : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (oid : Array Std.U8 11#usize) (digest : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok none
  else
    let x ← keccak.Xof.shake256
    let s ← lift (Array.to_slice tr)
    let x1 ← keccak.Xof.with x s
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 1#u8, i2 ]))
    let x2 ← keccak.Xof.with x1 s1
    let x3 ← keccak.Xof.with x2 ctx
    let s2 ← lift (Array.to_slice oid)
    let x4 ← keccak.Xof.with x3 s2
    let x5 ← keccak.Xof.with x4 digest
    let a ← keccak.Xof.digest64 x5
    ok (some a)

/-- [mldsa::hash::commitment_hash]: loop body 0:
    Source: 'common/mldsa/src/hash.rs' -/
@[rust_loop_body]
def _root_.mldsa.hash.commitment_hash_loop.body
  (w1 : Slice (Array Std.U32 256#usize)) (i : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (xof : keccak.Xof)
  (row : Array Std.U8 192#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keccak.Xof × (Array
    Std.U8 192#usize)) keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xof)
  | some r =>
    let a ← Slice.index_usize w1 r
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut row)
    let s1 ← encode.pack a i s 0#usize
    let row1 := to_slice_mut_back s1
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← 32#usize * i1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) row1
        { «end» := i2 }
    let xof1 ← keccak.Xof.absorb xof s2
    ok (cont (iter1, xof1, row1))

/-- [mldsa::hash::commitment_hash]: loop 0:
    Source: 'common/mldsa/src/hash.rs' -/
@[rust_loop]
def _root_.mldsa.hash.commitment_hash_loop
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Slice (Array Std.U32 256#usize)) (i : Std.U32) (xof : keccak.Xof)
  (row : Array Std.U8 192#usize) :
  Result keccak.Xof
  := do
  loop
    (fun (iter1, xof1, row1) => hash.commitment_hash_loop.body w1 i iter1 xof1
      row1)
    (iter, xof, row)

/-- [mldsa::hash::commitment_hash]:
    Source: 'common/mldsa/src/hash.rs' -/
def _root_.mldsa.hash.commitment_hash
  (set : params.Set) (mu : Array Std.U8 64#usize)
  (w1 : Slice (Array Std.U32 256#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← params.Set.params set
  let x ← keccak.Xof.shake256
  let s ← lift (Array.to_slice mu)
  let xof ← keccak.Xof.with x s
  let row := Array.repeat 192#usize 0#u8
  let xof1 ←
    hash.commitment_hash_loop { start := 0#usize, «end» := p.k } w1 p.w_bits
      xof row
  let c_tilde := Array.repeat 64#usize 0#u8
  let stream ← keccak.Xof.finish xof1
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) c_tilde
      { «end» := p.hash }
  let (_, s2) ← keccak.Stream.squeeze stream s1
  ok (index_mut_back s2)

end mldsa
