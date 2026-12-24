-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NilasHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas_hash

/-- [nilas::ext::keygen]:
    Source: 'nilas/src/ext.rs' -/
def _root_.nilas_hash.ext.keygen
  (set : mldsa.params.Set) (seed : Array Std.U8 32#usize) :
  Result (Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let i ← mldsa.params.Set.pk_len set
  let «public» ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← mldsa.params.Set.sk_len set
  let secret ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «public»)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut secret)
  let (made, s2, s3) ← mldsa.sign.keygen set seed s s1
  if made
  then
    let public1 := deref_mut_back s2
    let s4 := alloc.vec.Vec.deref public1
    let b ← mldsa.listed.filled set s4
    if b
    then let secret1 := deref_mut_back1 s3
         ok (some (public1, secret1))
    else ok none
  else ok none

/-- [nilas::ext::sign]:
    Source: 'nilas/src/ext.rs' -/
def _root_.nilas_hash.ext.sign
  (set : mldsa.params.Set) (secret : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i ← mldsa.params.Set.sig_len set
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (b, s1) ← mldsa.sign.sign set secret ctx message rnd s
  if b
  then let sig1 := deref_mut_back s1
       ok (some sig1)
  else ok none

/-- [nilas::ext::verify]:
    Source: 'nilas/src/ext.rs' -/
def _root_.nilas_hash.ext.verify
  (set : mldsa.params.Set) («public» : Slice Std.U8) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let b ← mldsa.listed.filled set «public»
  if b
  then mldsa.verify.verify set «public» ctx message sig
  else ok false

/-- [nilas::suite::SET]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.nilas_hash.suite.SET : mldsa.params.Set := mldsa.params.Set.MlDsa65

/-- [nilas::ext::verify_stock]:
    Source: 'nilas/src/ext.rs' -/
def _root_.nilas_hash.ext.verify_stock
  (key : Slice Std.U8) (ctx : Slice Std.U8) (message : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  mldsa.verify.verify suite.SET key ctx message sig

/-- [nilas::hash::h]:
    Source: 'nilas/src/hash.rs' -/
def _root_.nilas_hash.hash.h (input : Slice Std.U8) : Result (Array Std.U8 256#usize) := do
  let out := Array.repeat 256#usize 0#u8
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x input
  let s ← mldsa.keccak.Xof.finish x1
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [nilas::hash::g]:
    Source: 'nilas/src/hash.rs' -/
def _root_.nilas_hash.hash.g
  (label : Slice Std.U8) (input : Slice Std.U8) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let x ← mldsa.keccak.Xof.labelled label
  let x1 ← mldsa.keccak.Xof.with x input
  let s ← mldsa.keccak.Xof.finish x1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (deref_mut_back s2)

/-- [nilas::hash::keep_below_q]: loop body 0:
    Source: 'nilas/src/hash.rs' -/
@[rust_loop_body]
def _root_.nilas_hash.hash.keep_below_q_loop.body
  (block : Array Std.U8 168#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) (j : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × Std.Usize) (Std.Usize × (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (j, a))
  | some t =>
    let i ← 3#usize * t
    let i1 ← Array.index_usize block i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 3#usize * t
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize block i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let i8 ← lift (i2 ||| i7)
    let i9 ← 3#usize * t
    let i10 ← i9 + 2#usize
    let i11 ← Array.index_usize block i10
    let i12 ← lift (UScalar.cast .U32 i11)
    let i13 ← lift (i12 &&& 127#u32)
    let i14 ← i13 <<< 16#i32
    let z ← lift (i8 ||| i14)
    let b ← ct.open core.core.marker.CopyBool (z < mldsa.ring.Q)
    if b
    then
      if j < 256#usize
      then
        let a1 ← Array.update a j z
        let j1 ← j + 1#usize
        ok (cont (iter1, a1, j1))
      else ok (cont (iter1, a, j))
    else ok (cont (iter1, a, j))

/-- [nilas::hash::keep_below_q]: loop 0:
    Source: 'nilas/src/hash.rs' -/
@[rust_loop]
def _root_.nilas_hash.hash.keep_below_q_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (block : Array Std.U8 168#usize) (j : Std.Usize) :
  Result (Std.Usize × (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, a1, j1) => hash.keep_below_q_loop.body block iter1 a1 j1)
    (iter, a, j)

/-- [nilas::hash::keep_below_q]:
    Source: 'nilas/src/hash.rs' -/
@[reducible]
def _root_.nilas_hash.hash.keep_below_q
  (a : Array Std.U32 256#usize) (j : Std.Usize)
  (block : Array Std.U8 168#usize) :
  Result (Std.Usize × (Array Std.U32 256#usize))
  := do
  hash.keep_below_q_loop { start := 0#usize, «end» := 56#usize } a block j

/-- [nilas::hash::uniform]: loop body 0:
    Source: 'nilas/src/hash.rs' -/
@[rust_loop_body]
def _root_.nilas_hash.hash.uniform_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array Std.U32 256#usize) (block : Array Std.U8 168#usize)
  (j : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array Std.U32 256#usize) × (Array Std.U8 168#usize) × Std.Usize) ((Array
    Std.U32 256#usize) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, stream))
  | some _ =>
    if j < 256#usize
    then
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut block)
      let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
      let block1 := to_slice_mut_back s1
      let (j1, a1) ← hash.keep_below_q a j block1
      ok (cont (iter1, stream1, a1, block1, j1))
    else ok (cont (iter1, stream, a, block, j))

/-- [nilas::hash::uniform]: loop 0:
    Source: 'nilas/src/hash.rs' -/
@[rust_loop]
def _root_.nilas_hash.hash.uniform_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array Std.U32 256#usize) (block : Array Std.U8 168#usize)
  (j : Std.Usize) :
  Result ((Array Std.U32 256#usize) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, stream1, a1, block1, j1) => hash.uniform_loop.body iter1
      stream1 a1 block1 j1)
    (iter, stream, a, block, j)

/-- [nilas::hash::uniform]:
    Source: 'nilas/src/hash.rs' -/
def _root_.nilas_hash.hash.uniform
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U32 256#usize) × mldsa.keccak.Stream)
  := do
  let a := Array.repeat 256#usize 0#u32
  let block := Array.repeat 168#usize 0#u8
  hash.uniform_loop { start := 0#usize, «end» := 6#usize } stream a block
    0#usize

/-- [nilas::suite::K]
    Source: 'nilas/src/suite.rs' -/
@[global_simps, irreducible] def _root_.nilas_hash.suite.K : Std.Usize := 6#usize

/-- [nilas::hash::g_mod_q]: loop body 0:
    Source: 'nilas/src/hash.rs' -/
@[rust_loop_body]
def _root_.nilas_hash.hash.g_mod_q_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (pad : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array (Array Std.U32 256#usize) 6#usize)) (Array (Array Std.U32 256#usize)
    6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad)
  | some i =>
    let (a, stream1) ← hash.uniform stream
    let a1 ← Array.update pad i a
    ok (cont (iter1, stream1, a1))

/-- [nilas::hash::g_mod_q]: loop 0:
    Source: 'nilas/src/hash.rs' -/
@[rust_loop]
def _root_.nilas_hash.hash.g_mod_q_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (pad : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, stream1, pad1) => hash.g_mod_q_loop.body iter1 stream1 pad1)
    (iter, stream, pad)

/-- [nilas::hash::g_mod_q]:
    Source: 'nilas/src/hash.rs' -/
def _root_.nilas_hash.hash.g_mod_q
  (label : Slice Std.U8) (input : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let x1 ← mldsa.keccak.Xof.with x input
  let stream ← mldsa.keccak.Xof.finish x1
  let digest := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut digest)
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let a := Array.repeat 256#usize 0#u32
  let pad := Array.repeat 6#usize a
  let digest1 := to_slice_mut_back s1
  let pad1 ←
    hash.g_mod_q_loop { start := 0#usize, «end» := suite.K } stream1 pad
  ok (digest1, pad1)

/-- [nilas::hash::matrix]:
    Source: 'nilas/src/hash.rs' -/
def _root_.nilas_hash.hash.matrix (rho : Array Std.U8 32#usize) : Result mldsa.ring.Matrix := do
  mldsa.sample.expand_a suite.SET rho

end nilas_hash
