-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.Params
import Rust.Mldsa.Funs.Ring
import Rust.Mldsa.Funs.Round
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::encode::pack]: loop body 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.pack_loop0_loop0.body
  (y : Slice Std.U8) («at» : Std.Usize) (held : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((Slice Std.U8) × Std.Usize × Std.U64 × Std.U32) ((Slice
    Std.U8) × Std.Usize × Std.U64 × Std.U32))
  := do
  if «have» >= 8#u32
  then
    let i ← lift (UScalar.cast .U8 held)
    let s ← Slice.update y «at» i
    let at1 ← «at» + 1#usize
    let held1 ← held >>> 8#i32
    let have1 ← «have» - 8#u32
    ok (cont (s, at1, held1, have1))
  else ok (done (y, «at», held, «have»))

/-- [mldsa::encode::pack]: loop 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.pack_loop0_loop0
  (y : Slice Std.U8) («at» : Std.Usize) (held : Std.U64) («have» : Std.U32) :
  Result ((Slice Std.U8) × Std.Usize × Std.U64 × Std.U32)
  := do
  loop
    (fun (y1, at1, held1, have1) => encode.pack_loop0_loop0.body y1 at1 held1
      have1)
    (y, «at», held, «have»)

/-- [mldsa::encode::pack]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.pack_loop0.body
  (w : Array Std.U32 256#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8) («at» : Std.Usize)
  (held : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.Usize × Std.U64 × Std.U32) (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some j =>
    let i ← Array.index_usize w j
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let have1 ← «have» + bits
    let (y1, at1, held2, have2) ← encode.pack_loop0_loop0 y «at» held1 have1
    ok (cont (iter1, y1, at1, held2, have2))

/-- [mldsa::encode::pack]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 256#usize)
  (bits : Std.U32) (y : Slice Std.U8) («at» : Std.Usize) (held : Std.U64)
  («have» : Std.U32) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, y1, at1, held1, have1) => encode.pack_loop0.body w bits iter1
      y1 at1 held1 have1)
    (iter, y, «at», held, «have»)

/-- [mldsa::encode::pack]:
    Source: 'common/mldsa/src/encode.rs' -/
@[reducible]
def _root_.mldsa.encode.pack
  (w : Array Std.U32 256#usize) (bits : Std.U32) (y : Slice Std.U8)
  («from» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  encode.pack_loop0 { start := 0#usize, «end» := 256#usize } w bits y «from»
    0#u64 0#u32

/-- [mldsa::encode::unpack]: loop body 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.unpack_loop0_loop0.body
  (y : Slice Std.U8) (bits : Std.U32) («at» : Std.Usize) (held : Std.U64)
  («have» : Std.U32) :
  Result (ControlFlow (Std.Usize × Std.U64 × Std.U32) (Std.Usize × Std.U64 ×
    Std.U32))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize y «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let at1 ← «at» + 1#usize
    let have1 ← «have» + 8#u32
    ok (cont (at1, held1, have1))
  else ok (done («at», held, «have»))

/-- [mldsa::encode::unpack]: loop 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.unpack_loop0_loop0
  (y : Slice Std.U8) (bits : Std.U32) («at» : Std.Usize) (held : Std.U64)
  («have» : Std.U32) :
  Result (Std.Usize × Std.U64 × Std.U32)
  := do
  loop
    (fun (at1, held1, have1) => encode.unpack_loop0_loop0.body y bits at1 held1
      have1)
    («at», held, «have»)

/-- [mldsa::encode::unpack]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.unpack_loop0.body
  (y : Slice Std.U8) (bits : Std.U32) (mask : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 256#usize)
  («at» : Std.Usize) (held : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × Std.Usize × Std.U64 × Std.U32) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let (at1, held1, have1) ← encode.unpack_loop0_loop0 y bits «at» held «have»
    let i ← lift (held1 &&& mask)
    let i1 ← lift (UScalar.cast .U32 i)
    let a ← Array.update w j i1
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, a, at1, held2, have2))

/-- [mldsa::encode::unpack]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.unpack_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8) (bits : Std.U32)
  (w : Array Std.U32 256#usize) («at» : Std.Usize) (held : Std.U64)
  («have» : Std.U32) (mask : Std.U64) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, w1, at1, held1, have1) => encode.unpack_loop0.body y bits mask
      iter1 w1 at1 held1 have1)
    (iter, w, «at», held, «have»)

/-- [mldsa::encode::unpack]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.unpack
  (y : Slice Std.U8) («from» : Std.Usize) (bits : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  let w := Array.repeat 256#usize 0#u32
  let i ← 1#u64 <<< bits
  let mask ← i - 1#u64
  encode.unpack_loop0 { start := 0#usize, «end» := 256#usize } y bits w «from»
    0#u64 0#u32 mask

/-- [mldsa::encode::reflect]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.reflect_loop.body
  (b : Std.U32) (w : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i ← Array.index_usize w j
    let i1 ← ring.sub b i
    let a ← Array.update v j i1
    ok (cont (iter1, a))

/-- [mldsa::encode::reflect]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.reflect_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.U32)
  (w : Array Std.U32 256#usize) (v : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, v1) => encode.reflect_loop.body b w iter1 v1)
    (iter, v)

/-- [mldsa::encode::reflect]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.reflect
  (b : Std.U32) (w : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let v := Array.repeat 256#usize 0#u32
  encode.reflect_loop { start := 0#usize, «end» := 256#usize } b w v

/-- [mldsa::encode::pack_centred]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.pack_centred
  (w : Array Std.U32 256#usize) (b : Std.U32) (bits : Std.U32)
  (y : Slice Std.U8) («from» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let a ← encode.reflect b w
  encode.pack a bits y «from»

/-- [mldsa::encode::unpack_centred]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.unpack_centred
  (y : Slice Std.U8) («from» : Std.Usize) (b : Std.U32) (bits : Std.U32) :
  Result (Array Std.U32 256#usize)
  := do
  let a ← encode.unpack y «from» bits
  encode.reflect b a

/-- [mldsa::encode::copy]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.copy_loop.body
  («from» : Slice Std.U8) («at» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize «from» i1
    let i3 ← «to» + i
    let s ← Slice.update into i3 i2
    ok (cont (iter1, s))

/-- [mldsa::encode::copy]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.copy_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Slice Std.U8)
  («at» : Std.Usize) (into : Slice Std.U8) («to» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, into1) => encode.copy_loop.body «from» «at» «to» iter1 into1)
    (iter, into)

/-- [mldsa::encode::copy]:
    Source: 'common/mldsa/src/encode.rs' -/
@[reducible]
def _root_.mldsa.encode.copy
  («from» : Slice Std.U8) («at» : Std.Usize) (into : Slice Std.U8)
  («to» : Std.Usize) (n : Std.Usize) :
  Result (Slice Std.U8)
  := do
  encode.copy_loop { start := 0#usize, «end» := n } «from» «at» into «to»

/-- [mldsa::encode::pk_encode]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.pk_encode_loop.body
  (t1 : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (pk : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pk)
  | some r =>
    let a ← Slice.index_usize t1 r
    let i ← 320#usize * r
    let i1 ← 32#usize + i
    let pk1 ← encode.pack a 10#u32 pk i1
    ok (cont (iter1, pk1))

/-- [mldsa::encode::pk_encode]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.pk_encode_loop
  (iter : core.ops.range.Range Std.Usize)
  (t1 : Slice (Array Std.U32 256#usize)) (pk : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, pk1) => encode.pk_encode_loop.body t1 iter1 pk1)
    (iter, pk)

/-- [mldsa::encode::pk_encode]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.pk_encode
  (set : params.Set) (rho : Array Std.U8 32#usize)
  (t1 : Slice (Array Std.U32 256#usize)) (pk : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← lift (Array.to_slice rho)
  let pk1 ← encode.copy s 0#usize pk 0#usize 32#usize
  let p ← params.Set.params set
  encode.pk_encode_loop { start := 0#usize, «end» := p.k } t1 pk1

/-- [mldsa::encode::pk_decode]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.pk_decode_loop.body
  (pk : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (t1 : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t1)
  | some r =>
    let i ← 320#usize * r
    let i1 ← 32#usize + i
    let a ← encode.unpack pk i1 10#u32
    let s ← Slice.update t1 r a
    ok (cont (iter1, s))

/-- [mldsa::encode::pk_decode]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.pk_decode_loop
  (iter : core.ops.range.Range Std.Usize) (pk : Slice Std.U8)
  (t1 : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t11) => encode.pk_decode_loop.body pk iter1 t11)
    (iter, t1)

/-- [mldsa::encode::pk_decode]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.pk_decode
  (set : params.Set) (pk : Slice Std.U8) (t1 : Slice (Array Std.U32 256#usize))
  :
  Result ((Array Std.U8 32#usize) × (Slice (Array Std.U32 256#usize)))
  := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ← encode.copy pk 0#usize s 0#usize 32#usize
  let p ← params.Set.params set
  let rho1 := to_slice_mut_back s1
  let t11 ← encode.pk_decode_loop { start := 0#usize, «end» := p.k } pk t1
  ok (rho1, t11)

/-- [mldsa::encode::sk_encode]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sk_encode_loop0.body
  (a : Array (Array Std.U32 256#usize) 7#usize) (i : Std.U32) (i1 : Std.U32)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sk : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sk)
  | some i2 =>
    let a1 ← Array.index_usize a i2
    let i3 ← m * i2
    let i4 ← 128#usize + i3
    let sk1 ← encode.pack_centred a1 i i1 sk i4
    ok (cont (iter1, sk1))

/-- [mldsa::encode::sk_encode]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sk_encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 7#usize) (sk : Slice Std.U8)
  (i : Std.U32) (i1 : Std.U32) (m : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sk1) => encode.sk_encode_loop0.body a i i1 m iter1 sk1)
    (iter, sk)

/-- [mldsa::encode::sk_encode]: loop body 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sk_encode_loop1.body
  (a : Array (Array Std.U32 256#usize) 8#usize) (i : Std.Usize) (i1 : Std.U32)
  (i2 : Std.U32) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sk : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sk)
  | some i3 =>
    let a1 ← Array.index_usize a i3
    let i4 ← i + i3
    let i5 ← m * i4
    let i6 ← 128#usize + i5
    let sk1 ← encode.pack_centred a1 i1 i2 sk i6
    ok (cont (iter1, sk1))

/-- [mldsa::encode::sk_encode]: loop 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sk_encode_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize) (sk : Slice Std.U8)
  (i : Std.Usize) (i1 : Std.U32) (i2 : Std.U32) (m : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sk1) => encode.sk_encode_loop1.body a i i1 i2 m iter1 sk1)
    (iter, sk)

/-- [mldsa::encode::sk_encode]: loop body 2:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sk_encode_loop2.body
  (a : Array (Array Std.U32 256#usize) 8#usize) (i : Std.Usize)
  (i1 : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sk : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sk)
  | some i2 =>
    let a1 ← Array.index_usize a i2
    let i3 ← i1 + i
    let i4 ← m * i3
    let i5 ← 128#usize + i4
    let i6 ← 416#usize * i2
    let i7 ← i5 + i6
    let sk1 ← encode.pack_centred a1 4096#u32 13#u32 sk i7
    ok (cont (iter1, sk1))

/-- [mldsa::encode::sk_encode]: loop 2:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sk_encode_loop2
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize) (sk : Slice Std.U8)
  (i : Std.Usize) (i1 : Std.Usize) (m : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sk1) => encode.sk_encode_loop2.body a i i1 m iter1 sk1)
    (iter, sk)

/-- [mldsa::encode::sk_encode]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.sk_encode
  (set : params.Set) (s : encode.SecretParts) (sk : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let p ← params.Set.params set
  let i ← lift (UScalar.cast .Usize p.eta_bits)
  let m ← 32#usize * i
  let s1 ← lift (Array.to_slice s.rho)
  let sk1 ← encode.copy s1 0#usize sk 0#usize 32#usize
  let s2 ← lift (Array.to_slice s.key)
  let sk2 ← encode.copy s2 0#usize sk1 32#usize 32#usize
  let s3 ← lift (Array.to_slice s.tr)
  let sk3 ← encode.copy s3 0#usize sk2 64#usize 64#usize
  let sk4 ←
    encode.sk_encode_loop0 { start := 0#usize, «end» := p.l } s.s1 sk3 
      p.eta p.eta_bits m
  let sk5 ←
    encode.sk_encode_loop1 { start := 0#usize, «end» := p.k } s.s2 sk4 
      p.l p.eta p.eta_bits m
  encode.sk_encode_loop2 { start := 0#usize, «end» := p.k } s.t0 sk5 p.k p.l m

/-- [mldsa::encode::sk_decode]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sk_decode_loop0.body
  (sk : Slice Std.U8) (i : Std.U32) (i1 : Std.U32) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i2 =>
    let i3 ← m * i2
    let i4 ← 128#usize + i3
    let a1 ← encode.unpack_centred sk i4 i i1
    let a2 ← Array.update a i2 a1
    ok (cont (iter1, a2))

/-- [mldsa::encode::sk_decode]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sk_decode_loop0
  (iter : core.ops.range.Range Std.Usize) (sk : Slice Std.U8) (i : Std.U32)
  (i1 : Std.U32) (m : Std.Usize) (a : Array (Array Std.U32 256#usize) 7#usize)
  :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, a1) => encode.sk_decode_loop0.body sk i i1 m iter1 a1)
    (iter, a)

/-- [mldsa::encode::sk_decode]: loop body 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sk_decode_loop1.body
  (sk : Slice Std.U8) (i : Std.Usize) (i1 : Std.U32) (i2 : Std.U32)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i3 =>
    let i4 ← i + i3
    let i5 ← m * i4
    let i6 ← 128#usize + i5
    let a1 ← encode.unpack_centred sk i6 i1 i2
    let a2 ← Array.update a i3 a1
    ok (cont (iter1, a2))

/-- [mldsa::encode::sk_decode]: loop 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sk_decode_loop1
  (iter : core.ops.range.Range Std.Usize) (sk : Slice Std.U8) (i : Std.Usize)
  (i1 : Std.U32) (i2 : Std.U32) (m : Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, a1) => encode.sk_decode_loop1.body sk i i1 i2 m iter1 a1)
    (iter, a)

/-- [mldsa::encode::sk_decode]: loop body 2:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sk_decode_loop2.body
  (sk : Slice Std.U8) (i : Std.Usize) (i1 : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i2 =>
    let i3 ← i1 + i
    let i4 ← m * i3
    let i5 ← 128#usize + i4
    let i6 ← 416#usize * i2
    let i7 ← i5 + i6
    let a1 ← encode.unpack_centred sk i7 4096#u32 13#u32
    let a2 ← Array.update a i2 a1
    ok (cont (iter1, a2))

/-- [mldsa::encode::sk_decode]: loop 2:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sk_decode_loop2
  (iter : core.ops.range.Range Std.Usize) (sk : Slice Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (m : Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, a1) => encode.sk_decode_loop2.body sk i i1 m iter1 a1)
    (iter, a)

/-- [mldsa::encode::sk_decode]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.sk_decode
  (set : params.Set) (sk : Slice Std.U8) : Result encode.SecretParts := do
  let p ← params.Set.params set
  let i ← lift (UScalar.cast .Usize p.eta_bits)
  let m ← 32#usize * i
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 32#usize 0#u8
  let a2 := Array.repeat 64#usize 0#u8
  let a3 := Array.repeat 256#usize 0#u32
  let a4 := Array.repeat 7#usize a3
  let a5 := Array.repeat 256#usize 0#u32
  let a6 := Array.repeat 8#usize a5
  let a7 := Array.repeat 256#usize 0#u32
  let a8 := Array.repeat 8#usize a7
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let s1 ← encode.copy sk 0#usize s 0#usize 32#usize
  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
  let s3 ← encode.copy sk 32#usize s2 0#usize 32#usize
  let (s4, to_slice_mut_back2) ← lift (Array.to_slice_mut a2)
  let s5 ← encode.copy sk 64#usize s4 0#usize 64#usize
  let a9 := to_slice_mut_back2 s5
  let a10 := to_slice_mut_back1 s3
  let a11 := to_slice_mut_back s1
  let a12 ←
    encode.sk_decode_loop0 { start := 0#usize, «end» := p.l } sk p.eta
      p.eta_bits m a4
  let a13 ←
    encode.sk_decode_loop1 { start := 0#usize, «end» := p.k } sk p.l 
      p.eta p.eta_bits m a6
  let a14 ←
    encode.sk_decode_loop2 { start := 0#usize, «end» := p.k } sk p.k p.l m a8
  ok { rho := a11, key := a10, tr := a9, s1 := a12, s2 := a13, t0 := a14 }

/-- [mldsa::encode::hint_weight]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.hint_weight_loop.body
  (h : Slice (Array Bool 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some i =>
    let a ← Slice.index_usize h i
    let i1 ← round.weight a
    let n1 ← lift (core.num.U32.wrapping_add n i1)
    ok (cont (iter1, n1))

/-- [mldsa::encode::hint_weight]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.hint_weight_loop
  (iter : core.ops.range.Range Std.Usize) (h : Slice (Array Bool 256#usize))
  (n : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, n1) => encode.hint_weight_loop.body h iter1 n1)
    (iter, n)

/-- [mldsa::encode::hint_weight]:
    Source: 'common/mldsa/src/encode.rs' -/
@[reducible]
def _root_.mldsa.encode.hint_weight
  (h : Slice (Array Bool 256#usize)) (k : Std.Usize) : Result Std.U32 := do
  encode.hint_weight_loop { start := 0#usize, «end» := k } h 0#u32

/-- [mldsa::encode::list]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.list_loop.body
  (row : Array Bool 256#usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8)
  (index : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.Usize) (Std.Usize × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (index, y))
  | some j =>
    let b ← Array.index_usize row j
    if b
    then
      let i ← «from» + index
      let i1 ← lift (UScalar.cast .U8 j)
      let s ← Slice.update y i i1
      let index1 ← index + 1#usize
      ok (cont (iter1, s, index1))
    else ok (cont (iter1, y, index))

/-- [mldsa::encode::list]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.list_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array Bool 256#usize)
  (y : Slice Std.U8) («from» : Std.Usize) (index : Std.Usize) :
  Result (Std.Usize × (Slice Std.U8))
  := do
  loop
    (fun (iter1, y1, index1) => encode.list_loop.body row «from» iter1 y1
      index1)
    (iter, y, index)

/-- [mldsa::encode::list]:
    Source: 'common/mldsa/src/encode.rs' -/
@[reducible]
def _root_.mldsa.encode.list
  (row : Array Bool 256#usize) (y : Slice Std.U8) («from» : Std.Usize)
  (index : Std.Usize) :
  Result (Std.Usize × (Slice Std.U8))
  := do
  encode.list_loop { start := 0#usize, «end» := 256#usize } row y «from» index

/-- [mldsa::encode::hint_pack]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.hint_pack_loop0.body
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (y : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← «from» + i
    let s ← Slice.update y i1 0#u8
    ok (cont (iter1, s))

/-- [mldsa::encode::hint_pack]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.hint_pack_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8)
  («from» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, y1) => encode.hint_pack_loop0.body «from» iter1 y1)
    (iter, y)

/-- [mldsa::encode::hint_pack]: loop body 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.hint_pack_loop1.body
  (h : Slice (Array Bool 256#usize)) (omega : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8)
  (index : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.Usize) (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let a ← Slice.index_usize h i
    let (index1, y1) ← encode.list a y «from» index
    let i1 ← «from» + omega
    let i2 ← i1 + i
    let i3 ← lift (UScalar.cast .U8 index1)
    let s ← Slice.update y1 i2 i3
    ok (cont (iter1, s, index1))

/-- [mldsa::encode::hint_pack]: loop 1:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.hint_pack_loop1
  (iter : core.ops.range.Range Std.Usize) (h : Slice (Array Bool 256#usize))
  (omega : Std.Usize) (y : Slice Std.U8) («from» : Std.Usize)
  (index : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, y1, index1) => encode.hint_pack_loop1.body h omega «from»
      iter1 y1 index1)
    (iter, y, index)

/-- [mldsa::encode::hint_pack]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.hint_pack
  (h : Slice (Array Bool 256#usize)) (k : Std.Usize) (omega : Std.Usize)
  (y : Slice Std.U8) («from» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let y1 ← encode.hint_pack_loop0 { start := 0#usize, «end» := omega } y «from»
  encode.hint_pack_loop1 { start := 0#usize, «end» := k } h omega y1 «from»
    0#usize

/-- [mldsa::encode::mark]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.mark_loop.body
  (y : Slice Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Bool 256#usize)
  (rise : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    256#usize) × Bool) ((Array Bool 256#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, rise))
  | some j =>
    let (rise1, iter2) ←
      if j > first
      then
        do
        let i ← j - 1#usize
        let i1 ← Slice.index_usize y i
        let i2 ← Slice.index_usize y j
        let b ← if i1 >= i2
                then ok false
                else ok rise
        ok (b, iter1)
      else ok (rise, iter1)
    let i ← Slice.index_usize y j
    let i1 ← lift (UScalar.cast .Usize i)
    let a ← Array.update row i1 true
    ok (cont (iter2, a, rise1))

/-- [mldsa::encode::mark]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.mark_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8)
  (first : Std.Usize) (row : Array Bool 256#usize) (rise : Bool) :
  Result ((Array Bool 256#usize) × Bool)
  := do
  loop
    (fun (iter1, row1, rise1) => encode.mark_loop.body y first iter1 row1
      rise1)
    (iter, row, rise)

/-- [mldsa::encode::mark]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.mark
  (y : Slice Std.U8) (first : Std.Usize) («end» : Std.Usize) :
  Result ((Array Bool 256#usize) × Bool)
  := do
  let row := Array.repeat 256#usize false
  encode.mark_loop { start := first, «end» } y first row true

/-- [mldsa::encode::zeros]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.zeros_loop.body
  (y : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (zero : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zero)
  | some j =>
    let i ← Slice.index_usize y j
    if i != 0#u8
    then ok (cont (iter1, false))
    else ok (cont (iter1, zero))

/-- [mldsa::encode::zeros]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.zeros_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8) (zero : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, zero1) => encode.zeros_loop.body y iter1 zero1)
    (iter, zero)

/-- [mldsa::encode::zeros]:
    Source: 'common/mldsa/src/encode.rs' -/
@[reducible]
def _root_.mldsa.encode.zeros
  (y : Slice Std.U8) (first : Std.Usize) («end» : Std.Usize) :
  Result Bool
  := do
  encode.zeros_loop { start := first, «end» } y true

/-- [mldsa::encode::hint_unpack]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.hint_unpack_loop.body
  (y : Slice Std.U8) (omega : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (h : Slice (Array Bool 256#usize))
  (good : Bool) (index : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Bool
    256#usize)) × Bool × Std.Usize) ((Slice (Array Bool 256#usize)) × Bool ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, good, index))
  | some i =>
    let i1 ← omega + i
    let i2 ← Slice.index_usize y i1
    let «end» ← lift (UScalar.cast .Usize i2)
    if «end» < index
    then ok (cont (iter1, h, false, index))
    else
      if «end» > omega
      then ok (cont (iter1, h, false, index))
      else
        let (row, rise) ← encode.mark y index «end»
        let (_, index_mut_back) ← Slice.index_mut_usize h i
        if rise
        then let s := index_mut_back row
             ok (cont (iter1, s, good, «end»))
        else let s := index_mut_back row
             ok (cont (iter1, s, false, «end»))

/-- [mldsa::encode::hint_unpack]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.hint_unpack_loop
  (iter : core.ops.range.Range Std.Usize) (h : Slice (Array Bool 256#usize))
  (y : Slice Std.U8) (omega : Std.Usize) (good : Bool) (index : Std.Usize) :
  Result ((Slice (Array Bool 256#usize)) × Bool × Std.Usize)
  := do
  loop
    (fun (iter1, h1, good1, index1) => encode.hint_unpack_loop.body y omega
      iter1 h1 good1 index1)
    (iter, h, good, index)

/-- [mldsa::encode::hint_unpack]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.hint_unpack
  (h : Slice (Array Bool 256#usize)) (y : Slice Std.U8) (k : Std.Usize)
  (omega : Std.Usize) :
  Result (Bool × (Slice (Array Bool 256#usize)))
  := do
  let (h1, good, index) ←
    encode.hint_unpack_loop { start := 0#usize, «end» := k } h y omega true
      0#usize
  let b ← encode.zeros y index omega
  if b
  then ok (good, h1)
  else ok (false, h1)

/-- [mldsa::encode::sig_encode]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sig_encode_loop.body
  (z : Slice (Array Std.U32 256#usize)) (i : Std.U32) (i1 : Std.Usize)
  (i2 : Std.U32) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sig : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sig)
  | some i3 =>
    let a ← Slice.index_usize z i3
    let i4 ← m * i3
    let i5 ← i1 + i4
    let sig1 ← encode.pack_centred a i i2 sig i5
    ok (cont (iter1, sig1))

/-- [mldsa::encode::sig_encode]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sig_encode_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.U32 256#usize))
  (sig : Slice Std.U8) (i : Std.U32) (i1 : Std.Usize) (i2 : Std.U32)
  (m : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sig1) => encode.sig_encode_loop.body z i i1 i2 m iter1 sig1)
    (iter, sig)

/-- [mldsa::encode::sig_encode]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.sig_encode
  (set : params.Set) (c_tilde : Slice Std.U8)
  (z : Slice (Array Std.U32 256#usize)) (h : Slice (Array Bool 256#usize))
  (sig : Slice Std.U8) :
  Result (Bool × (Slice Std.U8))
  := do
  let p ← params.Set.params set
  let i := Slice.len sig
  let i1 ← params.Set.sig_len set
  if i != i1
  then ok (false, sig)
  else
    let i2 := Slice.len c_tilde
    if i2 < p.hash
    then ok (false, sig)
    else
      let i3 ← encode.hint_weight h p.k
      let i4 ← lift (UScalar.cast .U32 p.omega)
      if i3 > i4
      then ok (false, sig)
      else
        let i5 ← lift (UScalar.cast .Usize p.z_bits)
        let m ← 32#usize * i5
        let sig1 ← encode.copy c_tilde 0#usize sig 0#usize p.hash
        let sig2 ←
          encode.sig_encode_loop { start := 0#usize, «end» := p.l } z sig1
            p.gamma1 p.hash p.z_bits m
        let i6 ← m * p.l
        let i7 ← p.hash + i6
        let sig3 ← encode.hint_pack h p.k p.omega sig2 i7
        ok (true, sig3)

/-- [mldsa::encode::sig_decode]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.sig_decode_loop.body
  (sig : Slice Std.U8) (i : Std.U32) (i1 : Std.Usize) (i2 : Std.U32)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i3 =>
    let i4 ← m * i3
    let i5 ← i1 + i4
    let a ← encode.unpack_centred sig i5 i i2
    let s ← Slice.update z i3 a
    ok (cont (iter1, s))

/-- [mldsa::encode::sig_decode]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.sig_decode_loop
  (iter : core.ops.range.Range Std.Usize) (sig : Slice Std.U8)
  (z : Slice (Array Std.U32 256#usize)) (i : Std.U32) (i1 : Std.Usize)
  (i2 : Std.U32) (m : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => encode.sig_decode_loop.body sig i i1 i2 m iter1 z1)
    (iter, z)

/-- [mldsa::encode::sig_decode]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.sig_decode
  (set : params.Set) (sig : Slice Std.U8) (z : Slice (Array Std.U32 256#usize))
  (h : Slice (Array Bool 256#usize)) :
  Result (Bool × (Slice (Array Std.U32 256#usize)) × (Slice (Array Bool
    256#usize)))
  := do
  let p ← params.Set.params set
  let i := Slice.len sig
  let i1 ← params.Set.sig_len set
  if i != i1
  then ok (false, z, h)
  else
    let i2 ← lift (UScalar.cast .Usize p.z_bits)
    let m ← 32#usize * i2
    let z1 ←
      encode.sig_decode_loop { start := 0#usize, «end» := p.l } sig z 
        p.gamma1 p.hash p.z_bits m
    let i3 ← m * p.l
    let i4 ← p.hash + i3
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sig
        { start := i4 }
    let (b, h1) ← encode.hint_unpack h s p.k p.omega
    ok (b, z1, h1)

/-- [mldsa::encode::w1_encode]: loop body 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop_body]
def _root_.mldsa.encode.w1_encode_loop.body
  (w1 : Slice (Array Std.U32 256#usize)) (i : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i1 =>
    let a ← Slice.index_usize w1 i1
    let i2 ← lift (UScalar.cast .Usize i)
    let i3 ← 32#usize * i2
    let i4 ← i3 * i1
    let y1 ← encode.pack a i y i4
    ok (cont (iter1, y1))

/-- [mldsa::encode::w1_encode]: loop 0:
    Source: 'common/mldsa/src/encode.rs' -/
@[rust_loop]
def _root_.mldsa.encode.w1_encode_loop
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Slice (Array Std.U32 256#usize)) (y : Slice Std.U8) (i : Std.U32) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, y1) => encode.w1_encode_loop.body w1 i iter1 y1)
    (iter, y)

/-- [mldsa::encode::w1_encode]:
    Source: 'common/mldsa/src/encode.rs' -/
def _root_.mldsa.encode.w1_encode
  (set : params.Set) (w1 : Slice (Array Std.U32 256#usize)) (y : Slice Std.U8)
  :
  Result (Slice Std.U8)
  := do
  let p ← params.Set.params set
  encode.w1_encode_loop { start := 0#usize, «end» := p.k } w1 y p.w_bits

end mldsa
