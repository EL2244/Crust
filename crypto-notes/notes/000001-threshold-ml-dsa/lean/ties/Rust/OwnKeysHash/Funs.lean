-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OwnKeysHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_keys_hash

/-- [own_key_timelock::field::P]
    Source: 'own-key-timelock/src/field.rs' -/
@[global_simps, irreducible] def _root_.own_keys_hash.field.P : Std.U32 := 3329#u32

/-- [own_key_timelock::field::W]
    Source: 'own-key-timelock/src/field.rs' -/
@[global_simps, irreducible] def _root_.own_keys_hash.field.W : Std.Usize := 21#usize

/-- [own_key_timelock::field::encode]: loop body 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop_body]
def _root_.own_keys_hash.field.encode_loop.body
  (v : Array Std.U16 21#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let a ← Array.index_usize v i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let b ← Array.index_usize v i3
    let i4 ← 3#usize * i
    let i5 ← lift (UScalar.cast .U8 a)
    let out1 ← Array.update out i4 i5
    let i6 ← a >>> 8#i32
    let i7 ← b <<< 4#i32
    let i8 ← lift (i6 ||| i7)
    let i9 ← 3#usize * i
    let i10 ← i9 + 1#usize
    let i11 ← lift (UScalar.cast .U8 i8)
    let out2 ← Array.update out1 i10 i11
    let i12 ← b >>> 4#i32
    let i13 ← 3#usize * i
    let i14 ← i13 + 2#usize
    let i15 ← lift (UScalar.cast .U8 i12)
    let a1 ← Array.update out2 i14 i15
    ok (cont (iter1, a1))

/-- [own_key_timelock::field::encode]: loop 0:
    Source: 'own-key-timelock/src/field.rs' -/
@[rust_loop]
def _root_.own_keys_hash.field.encode_loop
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U16 21#usize)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => field.encode_loop.body v iter1 out1)
    (iter, out)

/-- [own_key_timelock::field::encode]:
    Source: 'own-key-timelock/src/field.rs' -/
def _root_.own_keys_hash.field.encode
  (v : Array Std.U16 21#usize) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  let out1 ← field.encode_loop { start := 0#usize, «end» := 10#usize } v out
  let i ← Array.index_usize v 20#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← Array.update out1 30#usize i1
  let i2 ← Array.index_usize v 20#usize
  let i3 ← i2 >>> 8#i32
  let i4 ← lift (UScalar.cast .U8 i3)
  Array.update out2 31#usize i4

/-- [own_key_timelock::hash::number]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.number
  (x : mldsa.keccak.Xof) (n : Std.U64) : Result mldsa.keccak.Xof := do
  let a ← lift (core.num.U64.to_le_bytes n)
  let s ← lift (Array.to_slice a)
  mldsa.keccak.Xof.absorb_string x s

/-- [own_key_timelock::hash::place]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.place
  (x : mldsa.keccak.Xof) (d : Array Std.U8 64#usize) (label : Slice Std.U8) :
  Result mldsa.keccak.Xof
  := do
  let s ← lift (Array.to_slice d)
  let x1 ← mldsa.keccak.Xof.absorb_string x s
  mldsa.keccak.Xof.absorb_string x1 label

/-- [own_key_timelock::hash::value]: loop body 0:
    Source: 'own-key-timelock/src/hash.rs' -/
@[rust_loop_body]
def _root_.own_keys_hash.hash.value_loop.body
  (s : mldsa.keccak.Stream) (v : Array Std.U16 21#usize) (i : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U16 21#usize) ×
    Std.Usize) ((Array Std.U16 21#usize) × mldsa.keccak.Stream))
  := do
  if i < field.W
  then
    let (i1, s1) ← mldsa.keccak.Stream.byte s
    let a ← lift (UScalar.cast .U16 i1)
    let (i2, s2) ← mldsa.keccak.Stream.byte s1
    let b ← lift (UScalar.cast .U16 i2)
    let (i3, s3) ← mldsa.keccak.Stream.byte s2
    let c ← lift (UScalar.cast .U16 i3)
    let i4 ← lift (b &&& 15#u16)
    let i5 ← i4 <<< 8#i32
    let first ← lift (a ||| i5)
    let i6 ← b >>> 4#i32
    let i7 ← c <<< 4#i32
    let second ← lift (i6 ||| i7)
    let i8 ← lift (UScalar.cast .U32 first)
    let b1 ← ct.open core.core.marker.CopyBool (i8 < field.P)
    let (v1, i9) ←
      if b1
      then
        do
        let a1 ← Array.update v i first
        let i10 ← i + 1#usize
        ok (a1, i10)
      else ok (v, i)
    if i9 < field.W
    then
      let i10 ← lift (UScalar.cast .U32 second)
      let b2 ← ct.open core.core.marker.CopyBool (i10 < field.P)
      if b2
      then
        let a1 ← Array.update v1 i9 second
        let i11 ← i9 + 1#usize
        ok (cont (s3, a1, i11))
      else ok (cont (s3, v1, i9))
    else ok (cont (s3, v1, i9))
  else ok (done (v, s))

/-- [own_key_timelock::hash::value]: loop 0:
    Source: 'own-key-timelock/src/hash.rs' -/
@[rust_loop]
def _root_.own_keys_hash.hash.value_loop
  (s : mldsa.keccak.Stream) (v : Array Std.U16 21#usize) (i : Std.Usize) :
  Result ((Array Std.U16 21#usize) × mldsa.keccak.Stream)
  := do
  loop
    (fun (s1, v1, i1) => hash.value_loop.body s1 v1 i1)
    (s, v, i)

/-- [own_key_timelock::hash::value]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.value
  (s : mldsa.keccak.Stream) :
  Result ((Array Std.U16 21#usize) × mldsa.keccak.Stream)
  := do
  let v := Array.repeat 21#usize 0#u16
  hash.value_loop s v 0#usize

/-- [own_key_timelock::hash::word]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.word
  (s : mldsa.keccak.Stream) :
  Result ((Array Std.U8 32#usize) × mldsa.keccak.Stream)
  := do
  let out := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let out1 := to_slice_mut_back s3
  ok (out1, s2)

/-- [own_key_timelock::hash::context]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.context
  (epoch : Slice Std.U8) (view : Std.U64) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 99#u8,
        111#u8, 110#u8, 116#u8, 101#u8, 120#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x epoch
  let x2 ← hash.number x1 view
  mldsa.keccak.Xof.digest64 x2

/-- [own_key_timelock::hash::release]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.release
  (root : Array Std.U8 32#usize) (cx : Array Std.U8 64#usize) (j : Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 114#u8,
        101#u8, 108#u8, 101#u8, 97#u8, 115#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice root)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ← lift (Array.to_slice cx)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let x3 ← hash.number x2 j
  mldsa.keccak.Xof.digest32 x3

/-- [own_key_timelock::hash::announce]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.announce
  (cx : Array Std.U8 64#usize) (j : Std.U64) (r : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 25#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 97#u8,
        110#u8, 110#u8, 111#u8, 117#u8, 110#u8, 99#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice cx)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let x2 ← hash.number x1 j
  let s2 ← lift (Array.to_slice r)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
  mldsa.keccak.Xof.digest32 x3

/-- [own_key_timelock::hash::seed]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.seed
  (cx : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize) (j : Std.U64)
  (r : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 115#u8,
        101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice cx)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ← lift (Array.to_slice salt)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let x3 ← hash.number x2 j
  let s3 ← lift (Array.to_slice r)
  let x4 ← mldsa.keccak.Xof.absorb_string x3 s3
  mldsa.keccak.Xof.digest64 x4

/-- [own_key_timelock::hash::table]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.table (encoding : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 116#u8,
        97#u8, 98#u8, 108#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x encoding
  mldsa.keccak.Xof.digest64 x1

/-- [own_key_timelock::hash::batch]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.batch (encoding : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 98#u8,
        97#u8, 116#u8, 99#u8, 104#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x encoding
  mldsa.keccak.Xof.digest64 x1

/-- [own_key_timelock::hash::secret]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.secret
  (d : Array Std.U8 64#usize) (label : Slice Std.U8)
  (message : Array Std.U8 32#usize) (fresh : Array Std.U8 64#usize) :
  Result (Array Std.U16 21#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 115#u8,
        101#u8, 99#u8, 114#u8, 101#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← hash.place x d label
  let s1 ← lift (Array.to_slice message)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let s2 ← lift (Array.to_slice fresh)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
  let s3 ← mldsa.keccak.Xof.finish x3
  let (a, _) ← hash.value s3
  ok a

/-- [own_key_timelock::hash::expand]: loop body 0:
    Source: 'own-key-timelock/src/hash.rs' -/
@[rust_loop_body]
def _root_.own_keys_hash.hash.expand_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (a : alloc.vec.Vec (Array Std.U16 21#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U16 21#usize))) (mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U16 21#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, a))
  | some _ =>
    let (a1, s1) ← hash.value s
    let a2 ← alloc.vec.Vec.push a a1
    ok (cont (iter1, s1, a2))

/-- [own_key_timelock::hash::expand]: loop 0:
    Source: 'own-key-timelock/src/hash.rs' -/
@[rust_loop]
def _root_.own_keys_hash.hash.expand_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (a : alloc.vec.Vec (Array Std.U16 21#usize)) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (Array Std.U16 21#usize)))
  := do
  loop
    (fun (iter1, s1, a1) => hash.expand_loop0.body iter1 s1 a1)
    (iter, s, a)

/-- [own_key_timelock::hash::expand]: loop body 1:
    Source: 'own-key-timelock/src/hash.rs' -/
@[rust_loop_body]
def _root_.own_keys_hash.hash.expand_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (coins : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8
    32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coins)
  | some _ =>
    let (a, s1) ← hash.word s
    let coins1 ← alloc.vec.Vec.push coins a
    ok (cont (iter1, s1, coins1))

/-- [own_key_timelock::hash::expand]: loop 1:
    Source: 'own-key-timelock/src/hash.rs' -/
@[rust_loop]
def _root_.own_keys_hash.hash.expand_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (coins : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, s1, coins1) => hash.expand_loop1.body iter1 s1 coins1)
    (iter, s, coins)

/-- [own_key_timelock::hash::expand]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.expand
  (cx : Array Std.U8 64#usize) (sigma : Array Std.U16 21#usize) (n : Std.Usize)
  :
  Result ((alloc.vec.Vec (Array Std.U16 21#usize)) × (alloc.vec.Vec (Array
    Std.U8 32#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 101#u8,
        120#u8, 112#u8, 97#u8, 110#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice cx)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let a ← field.encode sigma
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let s3 ← mldsa.keccak.Xof.finish x2
  let a1 := alloc.vec.Vec.with_capacity (Array Std.U16 21#usize) n
  let coins := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) n
  let (s4, a2) ← hash.expand_loop0 { start := 0#usize, «end» := n } s3 a1
  let coins1 ← hash.expand_loop1 { start := 0#usize, «end» := n } s4 coins
  ok (a2, coins1)

/-- [own_key_timelock::hash::mask]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.mask
  (d : Array Std.U8 64#usize) (label : Slice Std.U8)
  (sigma : Array Std.U16 21#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 109#u8,
        97#u8, 115#u8, 107#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← hash.place x d label
  let a ← field.encode sigma
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let s2 ← mldsa.keccak.Xof.finish x2
  let (p, s3) ← hash.word s2
  let v := Array.repeat 64#usize 0#u8
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut v)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  let v1 := to_slice_mut_back s5
  ok (p, v1)

/-- [own_key_timelock::hash::wrap]:
    Source: 'own-key-timelock/src/hash.rs' -/
def _root_.own_keys_hash.hash.wrap
  (d : Array Std.U8 64#usize) (label : Slice Std.U8)
  (w : Array Std.U8 32#usize) (v : Array Std.U8 64#usize) (j : Std.U64)
  (c : Array Std.U8 1568#usize) (key : Array Std.U8 32#usize) :
  Result ((Array Std.U16 21#usize) × (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8, 45#u8, 116#u8,
        105#u8, 109#u8, 101#u8, 108#u8, 111#u8, 99#u8, 107#u8, 47#u8, 119#u8,
        114#u8, 97#u8, 112#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← hash.place x d label
  let s1 ← lift (Array.to_slice w)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let s2 ← lift (Array.to_slice v)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
  let x4 ← hash.number x3 j
  let s3 ← lift (Array.to_slice c)
  let x5 ← mldsa.keccak.Xof.absorb_string x4 s3
  let s4 ← lift (Array.to_slice key)
  let x6 ← mldsa.keccak.Xof.absorb_string x5 s4
  let s5 ← mldsa.keccak.Xof.finish x6
  let (tag, s6) ← hash.word s5
  let (a, _) ← hash.value s6
  ok (a, tag)

end own_keys_hash
