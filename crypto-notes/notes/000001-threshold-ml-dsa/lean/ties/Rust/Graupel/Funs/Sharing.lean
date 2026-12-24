-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::sharing::BITS]
    Source: 'graupel/core/src/sharing.rs' -/
@[global_simps, irreducible] def _root_.graupel.sharing.BITS : Std.U32 := 28#u32

/-- [graupel::sharing::write]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel.sharing.write_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← 2#usize * k
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 2#usize * k
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize x i4
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← i6 <<< sharing.BITS
    let i8 ← lift (i2 ||| i7)
    let a ← lift (core.num.U64.to_le_bytes i8)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 7#usize }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel::sharing::write]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel.sharing.write_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => sharing.write_loop.body x iter1 out1)
    (iter, out)

/-- [graupel::sharing::write]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.write
  (x : Slice Std.U32) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i := Slice.len x
  let i1 ← i / 2#usize
  let i2 ← i1 * 7#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 := Slice.len x
  let i4 ← i3 / 2#usize
  sharing.write_loop { start := 0#usize, «end» := i4 } x out

/-- [graupel::sharing::length]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.length (count : Std.Usize) : Result Std.Usize := do
  let i ← graupel_fhe.opening.LIMBS * count
  let i1 ← i / 2#usize
  i1 * 7#usize

/-- [graupel::sharing::SHARE_BYTES]
    Source: 'graupel/core/src/sharing.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sharing.SHARE_BYTES : Result Std.Usize := do
  let i ← graupel_fhe.opening.DEGREE
  sharing.length i

/-- [graupel::sharing::over]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel.sharing.over_loop.body
  (limb : Slice Std.U32) (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some k =>
    let i ← lift (UScalar.cast .U32 p)
    let i1 ← i - 1#u32
    let i2 ← Slice.index_usize limb k
    let i3 ← lift (core.num.U32.wrapping_sub i1 i2)
    let over1 ← lift («over» ||| i3)
    ok (cont (iter1, over1))

/-- [graupel::sharing::over]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel.sharing.over_loop
  (iter : core.ops.range.Range Std.Usize) (limb : Slice Std.U32) (p : Std.U64)
  («over» : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, over1) => sharing.over_loop.body limb p iter1 over1)
    (iter, «over»)

/-- [graupel::sharing::over]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.over (limb : Slice Std.U32) (p : Std.U64) : Result Std.U32 := do
  let i := Slice.len limb
  sharing.over_loop { start := 0#usize, «end» := i } limb p 0#u32

/-- [graupel::sharing::LOW]
    Source: 'graupel/core/src/sharing.rs' -/
@[global_simps, irreducible]
def _root_.graupel.sharing.LOW : Result Std.U64 := do let i ← 1#u64 <<< sharing.BITS
                                                      i - 1#u64

/-- [graupel::sharing::read]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel.sharing.read_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let word := Array.repeat 8#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) word
        { «end» := 7#usize }
    let i ← 7#usize * k
    let i1 ← 7#usize * k
    let i2 ← i1 + 7#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := index_mut_back s2
    let both ← lift (core.num.U64.from_le_bytes word1)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i3 ← sharing.LOW
    let i4 ← lift (both &&& i3)
    let i5 ← lift (UScalar.cast .U32 i4)
    let v1 ← alloc.vec.Vec.push v i5
    let out1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out1
    let i6 ← both >>> sharing.BITS
    let i7 ← lift (UScalar.cast .U32 i6)
    let v3 ← alloc.vec.Vec.push v2 i7
    let out2 := deref_mut_back1 v3
    ok (cont (iter1, out2))

/-- [graupel::sharing::read]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel.sharing.read_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => sharing.read_loop0.body bytes iter1 out1)
    (iter, out)

/-- [graupel::sharing::read]: loop body 1:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel.sharing.read_loop1.body
  (count : Std.Usize) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← i * count
    let i2 ← i + 1#usize
    let i3 ← i2 * count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := i1, «end» := i3 }
    let i4 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let i5 ← sharing.over s i4
    let any1 ← lift (any ||| i5)
    ok (cont (iter1, any1))

/-- [graupel::sharing::read]: loop 1:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel.sharing.read_loop1
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (any : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => sharing.read_loop1.body count out iter1 any1)
    (iter, any)

/-- [graupel::sharing::read]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.read
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) Abort)
  := do
  let i := Slice.len bytes
  let i1 ← sharing.length count
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← graupel_fhe.opening.LIMBS * count
    let v := alloc.vec.Vec.with_capacity Std.U32 i2
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let i3 ← graupel_fhe.opening.LIMBS * count
    let i4 ← i3 / 2#usize
    let out1 ← sharing.read_loop0 { start := 0#usize, «end» := i4 } bytes out
    let any ←
      sharing.read_loop1
        { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } count out1
        0#u32
    let i5 ← core.hint.black_box any
    let i6 ← i5 >>> 31#i32
    let b ← ct.open core.core.marker.CopyBool (i6 = 0#u32)
    if b
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [graupel::sharing::{graupel::sharing::Weighted}::phase]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.Weighted.phase
  (self : sharing.Weighted) (ring : graupel_fhe.opening.Ring)
  (ciphertext : graupel_fhe.opening.Ciphertext) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) ciphertext.c1
  let s := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.slots
  let s1 := alloc.vec.Vec.deref v1
  let share ← graupel_fhe.opening.Ring.mul ring s s1
  if self.first
  then
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) share
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) ciphertext.c0
    let s3 := alloc.vec.Vec.deref v3
    let s4 ← graupel_fhe.opening.Ring.add ring s2 s3
    let v4 := deref_mut_back1 s4
    ok (deref_mut_back v4)
  else ok share

/-- [graupel::sharing::{graupel::sharing::Weighted}::erase]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.Weighted.erase
  (self : sharing.Weighted) : Result sharing.Weighted := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.slots
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) v
  let z := deref_mut_back v1
  ok { self with slots := z }

/-- [graupel::sharing::less]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.less (u : Std.U8) (v : Std.U8) (p : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 u)
  let i1 ← p + i
  let i2 ← lift (UScalar.cast .U64 v)
  let i3 ← i1 - i2
  i3 % p

/-- [graupel::sharing::inverse]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel.sharing.inverse_loop.body
  (x : Std.U64) (p : Std.U64) (iter : core.ops.range.Range Std.U32)
  (y : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done y)
  | some k =>
    let i ← y * y
    let i1 ← i % p
    let i2 ← p - 2#u64
    let i3 ← sharing.BITS - 1#u32
    let i4 ← i3 - k
    let i5 ← i2 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let x1 ← if i6 = 1#u64
             then ok x
             else ok 1#u64
    let i7 ← i1 * x1
    let y1 ← i7 % p
    ok (cont (iter1, y1))

/-- [graupel::sharing::inverse]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel.sharing.inverse_loop
  (iter : core.ops.range.Range Std.U32) (x : Std.U64) (p : Std.U64)
  (y : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, y1) => sharing.inverse_loop.body x p iter1 y1)
    (iter, y)

/-- [graupel::sharing::inverse]:
    Source: 'graupel/core/src/sharing.rs' -/
@[reducible]
def _root_.graupel.sharing.inverse (x : Std.U64) (p : Std.U64) : Result Std.U64 := do
  sharing.inverse_loop { start := 0#u32, «end» := sharing.BITS } x p 1#u64

/-- [graupel::sharing::weight]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel.sharing.weight_loop.body
  (points : Slice Std.U8) (x : Std.U8) (a : Std.U8) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64) (under : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», under))
  | some k =>
    let i ← Slice.index_usize points k
    if i != a
    then
      let i1 ← Slice.index_usize points k
      let i2 ← sharing.less x i1 p
      let i3 ← «over» * i2
      let over1 ← i3 % p
      let i4 ← Slice.index_usize points k
      let i5 ← sharing.less a i4 p
      let i6 ← under * i5
      let under1 ← i6 % p
      ok (cont (iter1, over1, under1))
    else ok (cont (iter1, «over», under))

/-- [graupel::sharing::weight]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel.sharing.weight_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U8) (x : Std.U8)
  (a : Std.U8) (p : Std.U64) («over» : Std.U64) (under : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, over1, under1) => sharing.weight_loop.body points x a p iter1
      over1 under1)
    (iter, «over», under)

/-- [graupel::sharing::weight]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.weight
  (points : Slice Std.U8) (x : Std.U8) (a : Std.U8) (p : Std.U64) :
  Result Std.U64
  := do
  let i := Slice.len points
  let («over», under) ←
    sharing.weight_loop { start := 0#usize, «end» := i } points x a p 1#u64
      1#u64
  let i1 ← sharing.inverse under p
  let i2 ← «over» * i1
  i2 % p

/-- [graupel::sharing::lagrange]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel.sharing.lagrange_loop.body
  (points : Slice Std.U8) (x : Std.U8) (a : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let i2 ← sharing.weight points x a i1
    let a1 ← Array.update out i i2
    ok (cont (iter1, a1))

/-- [graupel::sharing::lagrange]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel.sharing.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U8) (x : Std.U8)
  (a : Std.U8) (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, out1) => sharing.lagrange_loop.body points x a iter1 out1)
    (iter, out)

/-- [graupel::sharing::lagrange]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.lagrange
  (points : Slice Std.U8) (x : Std.U8) (a : Std.U8) :
  Result (Array Std.U64 6#usize)
  := do
  let out := Array.repeat 6#usize 0#u64
  sharing.lagrange_loop
    { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } points x a out

/-- [graupel::sharing::{graupel::sharing::Weighted}::new]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.Weighted.new
  (ring : graupel_fhe.opening.Ring) (share : Slice Std.U32)
  (signers : Slice Std.U8) (party1 : Std.U8) :
  Result sharing.Weighted
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 share
  let residues ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) residues
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let a ← sharing.lagrange signers 0#u8 party1
  let s1 ← graupel_fhe.opening.Ring.scale ring s a
  let v2 := deref_mut_back1 s1
  let residues1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) residues1
  let s2 := alloc.vec.Vec.deref v3
  let z ← graupel_fhe.opening.Ring.from_residues ring s2
  let i ← Slice.index_usize signers 0#usize
  ok { slots := z, first := (i = party1) }

/-- [graupel::sharing::{graupel::sharing::Weighted}::first]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.Weighted.impl.first (self : sharing.Weighted) : Result Bool := do
  ok self.first

/-- [graupel::sharing::{graupel::sharing::Weighted}::slots]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel.sharing.Weighted.impl.slots
  (self : sharing.Weighted) : Result (Slice Std.U32) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.slots
  ok (alloc.vec.Vec.deref v)

end graupel
