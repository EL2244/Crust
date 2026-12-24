-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Draws
import Rust.GraupelKeygen.Funs.GraupelFheSrcDealer
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
import Rust.GraupelKeygen.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::upload::half]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.half
  (seed : Slice Std.U8) (row : graupel_fhe.table.Row) (p : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let v ← ext.label row.kind
  let s := alloc.vec.Vec.deref v
  hash.half seed s row.number p row.count

/-- [graupel_keygen::upload::narrow]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.narrow_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U32 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [graupel_keygen::upload::narrow]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => upload.narrow_loop.body x iter1 out1)
    (iter, out)

/-- [graupel_keygen::upload::narrow]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.narrow (x : Slice Std.U64) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len x
  upload.narrow_loop { start := 0#usize, «end» := i1 } x out

/-- [graupel_keygen::upload::GAMMA_WEIGHT]
    Source: 'graupel/keygen/src/upload.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.upload.GAMMA_WEIGHT : Array Std.I128 2#usize :=
  Array.make 2#usize [ 3478207438#i128, 141967651#i128 ]

/-- [graupel_keygen::upload::widen]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.widen_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [graupel_keygen::upload::widen]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.widen_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => upload.widen_loop.body x iter1 out1)
    (iter, out)

/-- [graupel_keygen::upload::widen]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.widen (x : Slice Std.U32) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len x
  upload.widen_loop { start := 0#usize, «end» := i1 } x out

/-- [graupel_keygen::upload::joined]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.joined_loop.body
  (values : Slice Std.I64) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← lift (UScalar.hcast .I64 sum)
    let i1 ← lift (core.num.I64.wrapping_mul i 3#i64)
    let i2 := Slice.len values
    let i3 ← i2 - 1#usize
    let i4 ← i3 - k
    let i5 ← Slice.index_usize values i4
    let i6 ← lift (core.num.I64.wrapping_add i1 i5)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i6 ]))
    let z ← graupel_fhe.dealer.residues s p
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let sum1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        0#usize
    ok (cont (iter1, sum1))

/-- [graupel_keygen::upload::joined]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.joined_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.I64)
  (p : Std.U64) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => upload.joined_loop.body values p iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::upload::joined]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.joined (values : Slice Std.I64) (p : Std.U64) : Result Std.U32 := do
  let i := Slice.len values
  upload.joined_loop { start := 0#usize, «end» := i } values p 0#u32

/-- [graupel_keygen::upload::adjust]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.adjust_loop.body
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.I64)
  (rest : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    Std.U64) (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some k =>
    let i ← Slice.index_usize digits k
    let i1 ← lift (core.num.I64.wrapping_add i 1#i64)
    let i2 ← rest % 3#u64
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_sub i1 i3)
    let s ← Slice.update digits k i4
    let rest1 ← rest / 3#u64
    ok (cont (iter1, s, rest1))

/-- [graupel_keygen::upload::adjust]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.adjust_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.I64)
  (rest : Std.U64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, digits1, rest1) => upload.adjust_loop.body iter1 digits1
      rest1)
    (iter, digits, rest)

/-- [graupel_keygen::upload::adjust]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.adjust
  (digits : Slice Std.I64) (claim : upload.Claim) :
  Result (Slice Std.I64)
  := do
  if claim.on_shares
  then ok digits
  else
    let i ← upload.joined digits claim.prime
    let sum ← lift (UScalar.cast .U64 i)
    let i1 ← claim.prime / 2#u64
    let i2 ← lift (core.num.U64.wrapping_sub i1 sum)
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i3 >>> 63#i32
    let i5 ← lift (IScalar.hcast .U64 i4)
    let above_half ← core.hint.black_box i5
    let i6 ← lift (UScalar.cast .U32 claim.digits)
    let i7 ← core.num.I64.pow 3#i64 i6
    let i8 ← lift (IScalar.hcast .U64 i7)
    let i9 ← i8 - 1#u64
    let i10 ← i9 / 2#u64
    let i11 ← lift (core.num.U64.wrapping_add sum i10)
    let i12 ← lift (claim.prime &&& above_half)
    let rest ← lift (core.num.U64.wrapping_sub i11 i12)
    upload.adjust_loop { start := 0#usize, «end» := claim.digits } digits rest

/-- [graupel_keygen::upload::adjust_digits]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.adjust_digits_loop.body
  (claims1 : Slice upload.Claim) (iter : core.ops.range.Range Std.Usize)
  (digits : Slice Std.I64) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    Std.Usize) (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some c =>
    let c1 ← Slice.index_usize claims1 c
    let i ← «at» + c1.digits
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) digits
        { start := «at», «end» := i }
    let c2 ← Slice.index_usize claims1 c
    let s1 ← upload.adjust s c2
    let c3 ← Slice.index_usize claims1 c
    let at1 ← «at» + c3.digits
    let digits1 := index_mut_back s1
    ok (cont (iter1, digits1, at1))

/-- [graupel_keygen::upload::adjust_digits]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.adjust_digits_loop
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.I64)
  (claims1 : Slice upload.Claim) («at» : Std.Usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, digits1, at1) => upload.adjust_digits_loop.body claims1 iter1
      digits1 at1)
    (iter, digits, «at»)

/-- [graupel_keygen::upload::adjust_digits]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.adjust_digits
  (digits : Slice Std.I64) (claims1 : Slice upload.Claim) :
  Result (Slice Std.I64)
  := do
  let i := Slice.len claims1
  upload.adjust_digits_loop { start := 0#usize, «end» := i } digits claims1
    0#usize

/-- [graupel_keygen::upload::weight]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.weight (k : Std.Usize) : Result Std.I128 := do
  let i ← lift (UScalar.cast_fromBool .Usize (k > 0#usize))
  Array.index_usize upload.GAMMA_WEIGHT i

/-- [graupel_keygen::upload::gamma_share]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.gamma_share_loop.body
  (masks_of_a : Slice Std.I128) (noise : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← upload.weight k
    let i1 ← Slice.index_usize masks_of_a k
    let i2 ← lift (core.num.I128.wrapping_mul i i1)
    let i3 ← i2 <<< 30#i32
    let i4 ← Slice.index_usize noise k
    let i5 ← lift (core.num.I128.wrapping_add i3 i4)
    let i6 ← 1#i128 <<< 53#i32
    let x ← lift (core.num.I128.wrapping_add i5 i6)
    let i7 ← x >>> 54#i32
    let i8 ← lift (IScalar.cast .I64 i7)
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1))

/-- [graupel_keygen::upload::gamma_share]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.gamma_share_loop
  (iter : core.ops.range.Range Std.Usize) (masks_of_a : Slice Std.I128)
  (noise : Slice Std.I128) (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => upload.gamma_share_loop.body masks_of_a noise iter1
      out1)
    (iter, out)

/-- [graupel_keygen::upload::gamma_share]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.gamma_share
  (masks_of_a : Slice Std.I128) (noise : Slice Std.I128) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I64 draws.places.GAMMA
  upload.gamma_share_loop { start := 0#usize, «end» := draws.places.GAMMA }
    masks_of_a noise out

/-- [graupel_keygen::upload::low_part]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.low_part_loop.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some r =>
    let poly := Array.repeat 256#usize 0#u32
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut poly)
    let i ← 256#usize * r
    let i1 ← r + 1#usize
    let i2 ← 256#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) t { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let poly1 := to_slice_mut_back s2
    let (_, a) ← mldsa.round.power2rounds poly1
    let a1 ← mldsa.ring.lifted a
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
    let i3 ← 416#usize * r
    let s4 ← mldsa.encode.pack_centred a1 4096#u32 13#u32 s3 i3
    let bytes1 := deref_mut_back s4
    ok (cont (iter1, bytes1))

/-- [graupel_keygen::upload::low_part]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.low_part_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => upload.low_part_loop.body t iter1 bytes1)
    (iter, bytes)

/-- [graupel_keygen::upload::low_part]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.low_part (t : Slice Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  let i ← 416#usize * 6#usize
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  upload.low_part_loop { start := 0#usize, «end» := 6#usize } t bytes

/-- [graupel_keygen::upload::public_key]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.public_key_loop.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (t1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t1)
  | some r =>
    let poly := Array.repeat 256#usize 0#u32
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut poly)
    let i ← 256#usize * r
    let i1 ← r + 1#usize
    let i2 ← 256#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) t { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let poly1 := to_slice_mut_back s2
    let (a, _) ← mldsa.round.power2rounds poly1
    let a1 ← Array.update t1 r a
    ok (cont (iter1, a1))

/-- [graupel_keygen::upload::public_key]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.public_key_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (t1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t11) => upload.public_key_loop.body t iter1 t11)
    (iter, t1)

/-- [graupel_keygen::upload::public_key]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.public_key
  (rho : Array Std.U8 32#usize) (t : Slice Std.U32) :
  Result (Array Std.U8 1952#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let t1 := Array.repeat 6#usize a
  let t11 ← upload.public_key_loop { start := 0#usize, «end» := 6#usize } t t1
  let pk := Array.repeat 1952#usize 0#u8
  let s ← lift (Array.to_slice t11)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut pk)
  let s2 ← mldsa.encode.pk_encode mldsa.params.Set.MlDsa65 rho s s1
  ok (to_slice_mut_back s2)

/-- [graupel_keygen::upload::gamma_opened]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.gamma_opened_loop.body
  (opened_a : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← upload.weight k
    let i1 ← Slice.index_usize opened_a k
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← i * i2
    let i4 ← 1#i128 <<< 23#i32
    let i5 ← i3 + i4
    let i6 ← i5 >>> 24#i32
    let i7 ← lift (IScalar.cast .I64 i6)
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1))

/-- [graupel_keygen::upload::gamma_opened]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.gamma_opened_loop
  (iter : core.ops.range.Range Std.Usize) (opened_a : Slice Std.I64)
  (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => upload.gamma_opened_loop.body opened_a iter1 out1)
    (iter, out)

/-- [graupel_keygen::upload::gamma_opened]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.gamma_opened
  (opened_a : Slice Std.I64) : Result (alloc.vec.Vec Std.I64) := do
  let out := alloc.vec.Vec.with_capacity Std.I64 draws.places.GAMMA
  upload.gamma_opened_loop { start := 0#usize, «end» := draws.places.GAMMA }
    opened_a out

/-- [graupel_keygen::upload::first_bound]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.first_bound
  (bounds : Slice Std.U8) (k : Std.Usize) : Result Std.U64 := do
  let word := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
  let i ← 14#usize * 8#usize
  let i1 ← i * k
  let i2 ← 14#usize * 8#usize
  let i3 ← i2 * k
  let i4 ← i3 + 8#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bounds { start := i1, «end» := i4 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let word1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes word1)

/-- [graupel_keygen::upload::trial_passes]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.trial_passes_loop.body
  (bounds : Slice Std.U8) (most : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some k =>
    if holds
    then let i ← upload.first_bound bounds k
         ok (cont (iter1, i <= most))
    else ok (cont (iter1, false))

/-- [graupel_keygen::upload::trial_passes]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.trial_passes_loop
  (iter : core.ops.range.Range Std.Usize) (bounds : Slice Std.U8)
  (most : Std.U64) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => upload.trial_passes_loop.body bounds most iter1
      holds1)
    (iter, holds)

/-- [graupel_keygen::upload::trial_passes]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.trial_passes
  (bounds : Slice Std.U8) (most : Std.U64) : Result Bool := do
  let holds ← graupel.gate.bounds_pass bounds
  upload.trial_passes_loop
    { start := 0#usize, «end» := graupel_fhe.generator.ATTEMPTS } bounds most
    holds

/-- [graupel_keygen::upload::trial_block]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.trial_block
  (table : Slice Std.U8) (most : Std.U64) :
  Result (core.result.Result (Array Std.U8 64#usize) graupel.Abort)
  := do
  let r ← ext.trial table
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (hash1, bounds) := val
    let s := alloc.vec.Vec.deref bounds
    let b ← upload.trial_passes s most
    if b
    then ok (core.result.Result.Ok hash1)
    else ok (core.result.Result.Err graupel.Abort.NoiseTooLarge)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 64#usize) (core.convert.FromSame graupel.Abort) residual

/-- [graupel_keygen::upload::t_part]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.t_part_loop0.body
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (s1 : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U32 256#usize) 5#usize))) (zeroize.Zeroizing (Array
    (Array Std.U32 256#usize) 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some c =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 5#usize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        s1
    let (a1, index_mut_back) ← Array.index_mut_usize a c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) low
    let i ← 256#usize * c
    let i1 ← c + 1#usize
    let i2 ← 256#usize * i1
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := i, «end» := i2 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let a2 := to_slice_mut_back s3
    let a3 := index_mut_back a2
    let z := deref_mut_back a3
    ok (cont (iter1, z))

/-- [graupel_keygen::upload::t_part]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.t_part_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s1 : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 5#usize))
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (Array (Array Std.U32 256#usize) 5#usize))
  := do
  loop
    (fun (iter1, s11) => upload.t_part_loop0.body low iter1 s11)
    (iter, s1)

/-- [graupel_keygen::upload::t_part]: loop body 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.t_part_loop1.body
  (s : Slice Std.I64)
  (product : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 6#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i1 ← graupel.fips.LEN_L
    let i2 ← i1 + i
    let i3 ← Slice.index_usize s i2
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 6#usize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        product
    let i4 ← i / 256#usize
    let i5 ← i % 256#usize
    let a1 ← Array.index_usize a i4
    let i6 ← Array.index_usize a1 i5
    let i7 ← lift (UScalar.hcast .I64 i6)
    let i8 ← lift (core.num.I64.wrapping_add i3 i7)
    let v1 ← alloc.vec.Vec.push v i8
    let sums1 := deref_mut_back v1
    ok (cont (iter1, sums1))

/-- [graupel_keygen::upload::t_part]: loop 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.t_part_loop1
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.I64)
  (product : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 6#usize))
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, sums1) => upload.t_part_loop1.body s product iter1 sums1)
    (iter, sums)

/-- [graupel_keygen::upload::t_part]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.t_part
  (rho : Array Std.U8 32#usize) (s : Slice Std.I64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat 5#usize a
  let s1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 5#usize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) a1
  let a2 := Array.repeat 256#usize 0#u32
  let a3 := Array.repeat 6#usize a2
  let product ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 6#usize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) a3
  let i ← graupel.fips.LEN_L
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.I64) s { «end» := i }
  let i1 ← graupel.fips.Q
  let low ← graupel_fhe.dealer.residues s2 i1
  let s11 ← upload.t_part_loop0 { start := 0#usize, «end» := 5#usize } s1 low
  let m ← graupel.hash.matrix rho
  let a4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      5#usize (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) s11
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize))) a4
      ()
  let (a5, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 6#usize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) product
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize))) a5
      ()
  let s5 ← mldsa.ring.Matrix.times m s3 s4
  let i2 ← graupel.fips.LEN_K
  let v := alloc.vec.Vec.with_capacity Std.I64 i2
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 ← graupel.fips.LEN_K
  let a6 := index_mut_back s5
  let product1 := deref_mut_back a6
  let sums1 ←
    upload.t_part_loop1 { start := 0#usize, «end» := i3 } s product1 sums
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) sums1
  let s6 := alloc.vec.Vec.deref v1
  let i4 ← graupel.fips.Q
  let z ← graupel_fhe.dealer.residues s6 i4
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s7 := alloc.vec.Vec.deref v2
  alloc.slice.Slice.to_vec core.clone.CloneU32 s7

/-- [graupel_keygen::upload::lock_row]: loop body 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.lock_row_loop0_loop0.body
  (error1 : Slice Std.I64) (c0 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i1 ← Slice.index_usize error1 k
    let i2 ← i * draws.places.OPENING
    let i3 ← i2 + k
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) c0 i3
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← lift (core.num.I64.wrapping_add i1 i5)
    let v1 ← alloc.vec.Vec.push v i6
    let sums1 := deref_mut_back v1
    ok (cont (iter1, sums1))

/-- [graupel_keygen::upload::lock_row]: loop 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.lock_row_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (error1 : Slice Std.I64)
  (c0 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, sums1) => upload.lock_row_loop0_loop0.body error1 c0 i iter1
      sums1)
    (iter, sums)

/-- [graupel_keygen::upload::lock_row]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.lock_row_loop0.body
  (v : alloc.vec.Vec Std.U64) (error1 : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (c0 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c0)
  | some i =>
    let v1 := alloc.vec.Vec.with_capacity Std.I64 draws.places.OPENING
    let sums ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v1
    let sums1 ←
      upload.lock_row_loop0_loop0
        { start := 0#usize, «end» := draws.places.OPENING } error1 c0 i sums
    let i1 ← i * draws.places.OPENING
    let i2 ← i + 1#usize
    let i3 ← i2 * draws.places.OPENING
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) c0 { start := i1, «end» := i3 }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sums1
    let s1 := alloc.vec.Vec.deref v2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let z ← graupel_fhe.dealer.residues s1 i4
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v3
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let c01 := index_mut_back s3
    ok (cont (iter1, c01))

/-- [graupel_keygen::upload::lock_row]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.lock_row_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (error1 : Slice Std.I64) (c0 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, c01) => upload.lock_row_loop0.body v error1 iter1 c01)
    (iter, c0)

/-- [graupel_keygen::upload::lock_row]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.lock_row
  (xi : Slice Std.I64) (row : graupel_fhe.table.Row) (c1 : Slice Std.U32)
  (error1 : Slice Std.I64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let r ← draws.places.G
  let i ← row.number / 4#usize
  let i1 ← i * draws.places.LOCK_KEY
  let key ← r.start + i1
  let r1 ← draws.places.G_OK
  let i2 ← row.number / 4#usize
  let i3 ← i2 * draws.places.OPENING
  let product ← r1.start + i3
  let r2 ← draws.places.OK
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi r2
  let i4 ← key + draws.places.LOCK_KEY
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi { start := key, «end» := i4 }
  let i5 ← product + draws.places.OPENING
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi { start := product, «end» := i5 }
  let c0 ← ext.lock_row row s s1 s2 c1
  let i6 := alloc.vec.Vec.len row.primes
  upload.lock_row_loop0 { start := 0#usize, «end» := i6 } row.primes error1 c0

/-- [graupel_keygen::upload::small_payload]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.small_payload
  (ring : graupel_fhe.opening.Ring) (kind : graupel_fhe.table.RowKind)
  (s1 : Slice Std.I64) (error1 : Slice Std.I64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let c0 ← graupel_fhe.opening.Ring.from_integers ring error1
  let b : Bool ←
    match kind with
    | graupel_fhe.table.RowKind.SigningKey => ok true
    | graupel_fhe.table.RowKind.Zero => ok false
    | graupel_fhe.table.RowKind.Lock => ok false
    | graupel_fhe.table.RowKind.Relinearize => ok false
    | graupel_fhe.table.RowKind.ToOpening => ok false
    | graupel_fhe.table.RowKind.Rotate16 => ok false
    | graupel_fhe.table.RowKind.Frobenius => ok false
    | graupel_fhe.table.RowKind.InvertZeta5 => ok false
    | graupel_fhe.table.RowKind.RotateSource => ok false
    | graupel_fhe.table.RowKind.Zeta11Source => ok false
    | graupel_fhe.table.RowKind.InvertSource => ok false
    | graupel_fhe.table.RowKind.Seed => ok false
    | graupel_fhe.table.RowKind.ConjugateKey => ok false
    | graupel_fhe.table.RowKind.Gamma => ok false
  if b
  then
    let s11 ← graupel_fhe.opening.Ring.from_integers ring s1
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) s11
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← graupel.fips.Q
    let a ← graupel_fhe.opening.Ring.scaled ring 1#u64 i
    let s2 ← graupel_fhe.opening.Ring.scale ring s a
    let (v1, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c0
    let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
    let v2 := deref_mut_back1 s2
    let s12 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) s12
    let s4 := alloc.vec.Vec.deref v3
    let s5 ← graupel_fhe.opening.Ring.add ring s3 s4
    let v4 := deref_mut_back3 s5
    ok (deref_mut_back2 v4)
  else ok c0

/-- [graupel_keygen::upload::uniform_half]: loop body 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.uniform_half_loop0_loop0.body
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) values
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v k
    let i1 ← lift (UScalar.cast .U32 i)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [graupel_keygen::upload::uniform_half]: loop 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.uniform_half_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => upload.uniform_half_loop0_loop0.body values iter1
      out1)
    (iter, out)

/-- [graupel_keygen::upload::uniform_half]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.uniform_half_loop0.body
  (seed : Slice Std.U8) (rk : graupel_fhe.table.RowKind) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i2
    let values ←
      upload.half seed { kind := rk, number := i, primes := v, count := i1 } i3
    let out1 ←
      upload.uniform_half_loop0_loop0 { start := 0#usize, «end» := i1 } out
        values
    ok (cont (iter1, out1))

/-- [graupel_keygen::upload::uniform_half]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.uniform_half_loop0
  (iter : core.ops.range.Range Std.Usize) (seed : Slice Std.U8)
  (rk : graupel_fhe.table.RowKind) (i : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (i1 : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => upload.uniform_half_loop0.body seed rk i v i1 iter1
      out1)
    (iter, out)

/-- [graupel_keygen::upload::uniform_half]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.uniform_half
  (seed : Slice Std.U8) (row : graupel_fhe.table.Row) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := alloc.vec.Vec.len row.primes
  let i1 ← i * row.count
  let out := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 := alloc.vec.Vec.len row.primes
  upload.uniform_half_loop0 { start := 0#usize, «end» := i2 } seed row.kind
    row.number row.primes row.count out

/-- [graupel_keygen::upload::one_row]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.one_row
  (ring : graupel_fhe.opening.Ring) (key : Slice Std.U32)
  (dealer : graupel_fhe.dealer.Dealer) (xi : Slice Std.I64)
  (seed : Slice Std.U8) (row : graupel_fhe.table.Row) (error1 : Slice Std.I64)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let c1 ← upload.uniform_half seed row
  match row.kind with
  | graupel_fhe.table.RowKind.SigningKey =>
    let r ← draws.places.S
    let r1 ← draws.places.S
    let i ← graupel.fips.LEN_L
    let i1 ← r1.start + i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) xi { r with «end» := i1 }
    let c0 ←
      upload.small_payload ring graupel_fhe.table.RowKind.SigningKey s error1
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c0
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 := alloc.vec.Vec.deref c1
    let z ← graupel_fhe.opening.Ring.from_residues ring s2
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s3 := alloc.vec.Vec.deref v1
    let z1 ← graupel_fhe.opening.Ring.mul ring s3 key
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let s4 := alloc.vec.Vec.deref v2
    let s5 ← graupel_fhe.opening.Ring.subtract ring s1 s4
    let v3 := deref_mut_back1 s5
    let c01 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c01
    let s6 := alloc.vec.Vec.deref v4
    let i2 ← graupel_fhe.opening.DEGREE
    let z2 ← graupel_fhe.opening.Ring.residues ring s6 i2
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z2
    let s7 := alloc.vec.Vec.deref v5
    alloc.slice.Slice.to_vec core.clone.CloneU32 s7
  | graupel_fhe.table.RowKind.Zero =>
    let r ← draws.places.S
    let r1 ← draws.places.S
    let i ← graupel.fips.LEN_L
    let i1 ← r1.start + i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) xi { r with «end» := i1 }
    let c0 ← upload.small_payload ring graupel_fhe.table.RowKind.Zero s error1
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c0
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 := alloc.vec.Vec.deref c1
    let z ← graupel_fhe.opening.Ring.from_residues ring s2
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s3 := alloc.vec.Vec.deref v1
    let z1 ← graupel_fhe.opening.Ring.mul ring s3 key
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let s4 := alloc.vec.Vec.deref v2
    let s5 ← graupel_fhe.opening.Ring.subtract ring s1 s4
    let v3 := deref_mut_back1 s5
    let c01 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) c01
    let s6 := alloc.vec.Vec.deref v4
    let i2 ← graupel_fhe.opening.DEGREE
    let z2 ← graupel_fhe.opening.Ring.residues ring s6 i2
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z2
    let s7 := alloc.vec.Vec.deref v5
    alloc.slice.Slice.to_vec core.clone.CloneU32 s7
  | graupel_fhe.table.RowKind.Lock =>
    let s := alloc.vec.Vec.deref c1
    upload.lock_row xi row s error1
  | graupel_fhe.table.RowKind.Relinearize =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.ToOpening =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.Rotate16 =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.Frobenius =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.InvertZeta5 =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.RotateSource =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.Zeta11Source =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.InvertSource =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.Seed =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.ConjugateKey =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1
  | graupel_fhe.table.RowKind.Gamma =>
    let s := alloc.vec.Vec.deref c1
    ext.main_row dealer row s error1

/-- [graupel_keygen::upload::row_at]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.row_at
  (ring : graupel_fhe.opening.Ring) (key : Slice Std.U32)
  (dealer : graupel_fhe.dealer.Dealer) (xi : Slice Std.I64)
  (seed : Slice Std.U8) (row : graupel_fhe.table.Row)
  (errors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) (r : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let b ← core.slice.Slice.is_empty errors
  if b
  then
    let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 row.count
    let s := alloc.vec.Vec.deref v
    upload.one_row ring key dealer xi seed row s
  else
    let z ← Slice.index_usize errors r
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    upload.one_row ring key dealer xi seed row s

/-- [graupel_keygen::upload::rows]: loop body 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.rows_loop.body
  (xi : Slice Std.I64) (table_seed : Array Std.U8 32#usize)
  (errors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  (ring : graupel_fhe.opening.Ring)
  (key : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (all : alloc.vec.Vec graupel_fhe.table.Row)
  (dealer : graupel_fhe.dealer.Dealer) (iter : core.ops.range.Range Std.Usize)
  (all1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all1)
  | some r =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) key
    let s := alloc.vec.Vec.deref v
    let s1 ← lift (Array.to_slice table_seed)
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) all r
    let v1 ← upload.row_at ring s dealer xi s1 r1 errors r
    let all2 ← alloc.vec.Vec.push all1 v1
    ok (cont (iter1, all2))

/-- [graupel_keygen::upload::rows]: loop 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.rows_loop
  (iter : core.ops.range.Range Std.Usize) (xi : Slice Std.I64)
  (table_seed : Array Std.U8 32#usize)
  (errors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  (ring : graupel_fhe.opening.Ring)
  (key : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (all : alloc.vec.Vec graupel_fhe.table.Row)
  (dealer : graupel_fhe.dealer.Dealer)
  (all1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all2) => upload.rows_loop.body xi table_seed errors ring key
      all dealer iter1 all2)
    (iter, all1)

/-- [graupel_keygen::upload::rows]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.rows
  (xi : Slice Std.I64) (gamma : Slice Std.I64)
  (table_seed : Array Std.U8 32#usize)
  (errors : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len xi
  let i1 ← draws.places.SECRETS
  massert (i = i1)
  let i2 := Slice.len gamma
  massert (i2 = draws.places.GAMMA)
  let ring ← graupel_fhe.opening.Ring.new
  let r ← draws.places.OK
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi r
  let key ← graupel_fhe.opening.Ring.from_integers ring s
  let all ← ext.rows_in_order
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi draws.places.SK
  let r1 ← draws.places.SK2
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi r1
  let r2 ← draws.places.OK
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi r2
  let r3 ← draws.places.S
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) xi r3
  let dealer ← ext.dealer s1 s2 s3 s4 gamma
  let i3 := alloc.vec.Vec.len all
  let all1 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i3
  let i4 := alloc.vec.Vec.len all
  upload.rows_loop { start := 0#usize, «end» := i4 } xi table_seed errors ring
    key all dealer all1

/-- [graupel_keygen::upload::write_row]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.write_row_loop.body
  (v : alloc.vec.Vec Std.U64) (i : Std.Usize) (c0 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← i1 * i
    let i3 ← i1 + 1#usize
    let i4 ← i3 * i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) c0 { start := i2, «end» := i4 }
    let v1 ← upload.widen s
    let s1 := alloc.vec.Vec.deref v1
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let out1 ← graupel.wire.write out s1 i5
    ok (cont (iter1, out1))

/-- [graupel_keygen::upload::write_row]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.write_row_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (v : alloc.vec.Vec Std.U64) (i : Std.Usize) (c0 : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => upload.write_row_loop.body v i c0 iter1 out1)
    (iter, out)

/-- [graupel_keygen::upload::write_row]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.write_row
  (out : alloc.vec.Vec Std.U8) (row : graupel_fhe.table.Row)
  (c0 : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len row.primes
  upload.write_row_loop { start := 0#usize, «end» := i } out row.primes
    row.count c0

/-- [graupel_keygen::upload::powers_sum]: loop body 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.powers_sum_loop0_loop0.body
  (prime : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 4#usize) (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × Std.U128) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some w =>
    let i ← Array.index_usize sum w
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← lift (UScalar.cast .U128 prime)
    let i3 ← i1 * i2
    let carry1 ← carry + i3
    let i4 ← lift (UScalar.cast .U64 carry1)
    let a ← Array.update sum w i4
    let carry2 ← carry1 >>> 64#i32
    ok (cont (iter1, a, carry2))

/-- [graupel_keygen::upload::powers_sum]: loop 1:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.powers_sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (prime : Std.U64)
  (sum : Array Std.U64 4#usize) (carry : Std.U128) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, sum1, carry1) => upload.powers_sum_loop0_loop0.body prime
      iter1 sum1 carry1)
    (iter, sum, carry)

/-- [graupel_keygen::upload::powers_sum]: loop body 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.powers_sum_loop0.body
  (coin : Slice Std.U64) (prime : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i := Slice.len coin
    let i1 ← i - 1#usize
    let i2 ← i1 - k
    let i3 ← Slice.index_usize coin i2
    let carry ← lift (UScalar.cast .U128 i3)
    let sum1 ←
      upload.powers_sum_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        prime sum carry
    ok (cont (iter1, sum1))

/-- [graupel_keygen::upload::powers_sum]: loop 0:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.powers_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (coin : Slice Std.U64)
  (prime : Std.U64) (sum : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, sum1) => upload.powers_sum_loop0.body coin prime iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::upload::powers_sum]: loop body 2:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.upload.powers_sum_loop1.body
  (sum : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some w =>
    let i ← 8#usize * w
    let i1 ← w + 1#usize
    let i2 ← 8#usize * i1
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize sum w
    let a ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let bytes1 := index_mut_back s2
    ok (cont (iter1, bytes1))

/-- [graupel_keygen::upload::powers_sum]: loop 2:
    Source: 'graupel/keygen/src/upload.rs' -/
@[rust_loop]
def _root_.graupel_keygen.upload.powers_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 4#usize)
  (bytes : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, bytes1) => upload.powers_sum_loop1.body sum iter1 bytes1)
    (iter, bytes)

/-- [graupel_keygen::upload::powers_sum]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.powers_sum
  (coin : Slice Std.U64) (prime : Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let sum := Array.repeat 4#usize 0#u64
  let i := Slice.len coin
  let sum1 ←
    upload.powers_sum_loop0 { start := 0#usize, «end» := i } coin prime sum
  let bytes := Array.repeat 32#usize 0#u8
  upload.powers_sum_loop1 { start := 0#usize, «end» := 4#usize } sum1 bytes

/-- [graupel_keygen::upload::seeds]:
    Source: 'graupel/keygen/src/upload.rs' -/
def _root_.graupel_keygen.upload.seeds
  (omega_1 : Array Std.U64 12#usize) (prime : Std.U64) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) omega_1
      { «end» := 10#usize }
  let a ← upload.powers_sum s prime
  let s1 ← lift (Array.to_slice omega_1)
  let a1 ← upload.powers_sum s1 prime
  ok (a, a1)

/-- [graupel_keygen::upload::TRIAL_BOUND]
    Source: 'graupel/keygen/src/upload.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.upload.TRIAL_BOUND : Std.U64 := 4134974135782270580#u64

end graupel_keygen
