-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Params
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::sign::mu]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.mu
  (tr : Array Std.U8 64#usize) (formatted : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  mldsa.hash.mu_internal tr formatted

/-- [nunatak_stateless::sign::rows]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.rows_loop.body
  (w1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize w1 i
    let i2 ← i / 256#usize
    let i3 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize out i2
    let i4 ← lift (UScalar.cast .U32 i1)
    let a1 ← Array.update a i3 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_stateless::sign::rows]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.rows_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.U8)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => sign.rows_loop.body w1 iter1 out1)
    (iter, out)

/-- [nunatak_stateless::sign::rows]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.rows
  (w1 : Slice Std.U8) : Result (Array (Array Std.U32 256#usize) 8#usize) := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 8#usize a
  sign.rows_loop { start := 0#usize, «end» := params.COMMIT_LEN } w1 out

/-- [nunatak_stateless::sign::short]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.short_loop.body
  (z : Slice Std.I32) (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i =>
    let i1 ← Slice.index_usize z i
    let i2 ← mldsa.ring.size i1
    let i3 ← params.GAMMA1
    let i4 ← lift (IScalar.hcast .U32 i3)
    let i5 ← i4 - params.BETA
    if i2 >= i5
    then ok (cont (iter1, false))
    else ok (cont (iter1, fits))

/-- [nunatak_stateless::sign::short]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.short_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I32) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => sign.short_loop.body z iter1 fits1)
    (iter, fits)

/-- [nunatak_stateless::sign::short]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.short (z : Slice Std.I32) : Result Bool := do
  let i := Slice.len z
  sign.short_loop { start := 0#usize, «end» := i } z true

/-- [nunatak_stateless::sign::C_TILDE_LEN]
    Source: 'nunatak-stateless/src/sign.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.sign.C_TILDE_LEN : Std.Usize := 48#usize

/-- [nunatak_stateless::sign::signature]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.signature_loop0.body
  (z : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (response : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done response)
  | some i =>
    let i1 ← Slice.index_usize z i
    let i2 ← mldsa.ring.from_signed i1
    let i3 ← i / 256#usize
    let i4 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize response i3
    let a1 ← Array.update a i4 i2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_stateless::sign::signature]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.signature_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I32)
  (response : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, response1) => sign.signature_loop0.body z iter1 response1)
    (iter, response)

/-- [nunatak_stateless::sign::signature]: loop body 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.signature_loop1.body
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (target : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (h : Array (Array Bool 256#usize) 8#usize) (reached : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Bool
    256#usize) 8#usize) × Bool) ((Array (Array Bool 256#usize) 8#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, reached))
  | some r =>
    let a ← Array.index_usize w r
    let a1 ← mldsa.round.high_bits mldsa.params.Set.MlDsa65 a
    let a2 ← Array.index_usize target r
    let a3 ← mldsa.round.differences a1 a2
    let h1 ← Array.update h r a3
    let a4 ← Array.index_usize h1 r
    let a5 ← Array.index_usize w r
    let a6 ← mldsa.round.use_hints mldsa.params.Set.MlDsa65 a4 a5
    let a7 ← Array.index_usize target r
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a6 a7
    if b
    then ok (cont (iter1, h1, false))
    else ok (cont (iter1, h1, reached))

/-- [nunatak_stateless::sign::signature]: loop 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.signature_loop1
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (target : Array (Array Std.U32 256#usize) 8#usize)
  (h : Array (Array Bool 256#usize) 8#usize) (reached : Bool) :
  Result ((Array (Array Bool 256#usize) 8#usize) × Bool)
  := do
  loop
    (fun (iter1, h1, reached1) => sign.signature_loop1.body w target iter1 h1
      reached1)
    (iter, h, reached)

/-- [nunatak_stateless::sign::signature]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.signature
  («public» : mldsa.verify.PublicKey) (c_tilde : Slice Std.U8)
  (c : Array Std.U32 256#usize) (z : Slice Std.I32) (w1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len c_tilde
  if i != sign.C_TILDE_LEN
  then ok none
  else
    let i1 := Slice.len z
    if i1 != params.NONCE_LEN
    then ok none
    else
      let i2 := Slice.len w1
      if i2 != params.COMMIT_LEN
      then ok none
      else
        let b ← sign.short z
        if b
        then
          let a := Array.repeat 256#usize 0#u32
          let response := Array.repeat 7#usize a
          let response1 ←
            sign.signature_loop0
              { start := 0#usize, «end» := params.NONCE_LEN } z response
          let a1 := Array.repeat 256#usize 0#u32
          let w := Array.repeat 8#usize a1
          let s ← lift (Array.to_slice response1)
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut w)
          let s2 ← mldsa.verify.PublicKey.estimate_for «public» c s s1
          let target ← sign.rows w1
          let a2 := Array.repeat 256#usize false
          let h := Array.repeat 8#usize a2
          let w2 := to_slice_mut_back s2
          let (h1, reached) ←
            sign.signature_loop1 { start := 0#usize, «end» := params.K } w2
              target h true
          let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.SIG_LEN
          if reached
          then
            let s3 ← lift (Array.to_slice response1)
            let s4 ← lift (Array.to_slice h1)
            let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
            let (b1, s6) ←
              mldsa.encode.sig_encode mldsa.params.Set.MlDsa65 c_tilde s3 s4 s5
            if b1
            then let sig1 := deref_mut_back s6
                 ok (some sig1)
            else ok none
          else ok none
        else ok none

/-- [nunatak_stateless::sign::response]: loop body 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.response_loop0_loop0.body
  (dithers : Slice Std.U32) (masks : Slice Std.I32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (u : Std.U32) (m : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.I32)
    (Std.U32 × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (u, m))
  | some j =>
    let i1 ← params.NONCE_LEN * j
    let i2 ← i1 + i
    let i3 ← Slice.index_usize dithers i2
    let u1 ← lift (core.num.U32.wrapping_add u i3)
    let i4 ← params.NONCE_LEN * j
    let i5 ← i4 + i
    let i6 ← Slice.index_usize masks i5
    let m1 ← lift (core.num.I32.wrapping_add m i6)
    ok (cont (iter1, u1, m1))

/-- [nunatak_stateless::sign::response]: loop 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.response_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dithers : Slice Std.U32)
  (masks : Slice Std.I32) (i : Std.Usize) (u : Std.U32) (m : Std.I32) :
  Result (Std.U32 × Std.I32)
  := do
  loop
    (fun (iter1, u1, m1) => sign.response_loop0_loop0.body dithers masks i
      iter1 u1 m1)
    (iter, u, m)

/-- [nunatak_stateless::sign::response]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.response_loop0.body
  (psi : Slice Std.U32) (g : Slice Std.U8) (dithers : Slice Std.U32)
  (masks : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.I32) (rest : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32) × Std.I32) ((alloc.vec.Vec Std.I32) × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, rest))
  | some i =>
    let (u, m) ←
      sign.response_loop0_loop0 { start := 0#usize, «end» := params.PARTIES }
        dithers masks i 0#u32 0#i32
    let i1 ← Slice.index_usize psi i
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← Slice.index_usize g i
    let i4 ← lift (UScalar.hcast .I32 i3)
    let i5 ← lift (core.num.I32.wrapping_add i2 i4)
    let i6 ← lift (UScalar.hcast .I32 u)
    let t ← lift (core.num.I32.wrapping_sub i5 i6)
    let i7 ← lift (t &&& 7#i32)
    let rest1 ← lift (rest ||| i7)
    let i8 ← t >>> 3#i32
    let i9 ← lift (UScalar.hcast .I32 params.G)
    let i10 ← lift (core.num.I32.wrapping_sub i8 i9)
    let i11 ← lift (core.num.I32.wrapping_sub i10 m)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) z
        i
    let z1 := index_mut_back i11
    ok (cont (iter1, z1, rest1))

/-- [nunatak_stateless::sign::response]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.response_loop0
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (g : Slice Std.U8) (dithers : Slice Std.U32) (masks : Slice Std.I32)
  (z : alloc.vec.Vec Std.I32) (rest : Std.I32) :
  Result ((alloc.vec.Vec Std.I32) × Std.I32)
  := do
  loop
    (fun (iter1, z1, rest1) => sign.response_loop0.body psi g dithers masks
      iter1 z1 rest1)
    (iter, z, rest)

/-- [nunatak_stateless::sign::response]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.response
  (psi : Slice Std.U32) (g : Slice Std.U8) (dithers : Slice Std.U32)
  (masks : Slice Std.I32) :
  Result (Option (alloc.vec.Vec Std.I32))
  := do
  let four ← params.PARTIES * params.NONCE_LEN
  let i := Slice.len psi
  if i != params.NONCE_LEN
  then ok none
  else
    let i1 := Slice.len g
    if i1 != params.NONCE_LEN
    then ok none
    else
      let i2 := Slice.len dithers
      if i2 != four
      then ok none
      else
        let i3 := Slice.len masks
        if i3 != four
        then ok none
        else
          let z ←
            alloc.vec.from_elem core.clone.CloneI32 0#i32 params.NONCE_LEN
          let (z1, rest) ←
            sign.response_loop0 { start := 0#usize, «end» := params.NONCE_LEN }
              psi g dithers masks z 0#i32
          let b ← ct.open core.core.marker.CopyBool (rest != 0#i32)
          if b
          then
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes) z1
            ok none
          else
            let s := alloc.vec.Vec.deref z1
            ct.open_slice core.marker.CopyI32 s
            ok (some z1)

/-- [nunatak_stateless::sign::below]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.below (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub a b)
  i >>> 31#i32

/-- [nunatak_stateless::sign::first_outside]: loop body 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.first_outside_loop0_loop0.body
  (v : Slice Std.U32) (low : Std.U32) («end» : Std.U32) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (outside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let x ← Slice.index_usize v i1
    let i2 ← sign.below x low
    let i3 ← sign.below x «end»
    let i4 ← lift (1#u32 ^^^ i3)
    let i5 ← lift (i2 ||| i4)
    let outside1 ← lift (outside ||| i5)
    ok (cont (iter1, outside1))

/-- [nunatak_stateless::sign::first_outside]: loop 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.first_outside_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (low : Std.U32)
  («end» : Std.U32) (p : Std.Usize) (outside : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, outside1) => sign.first_outside_loop0_loop0.body v low «end» p
      iter1 outside1)
    (iter, outside)

/-- [nunatak_stateless::sign::first_outside]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.first_outside_loop0.body
  (v : Slice Std.U32) (count : Std.Usize) (low : Std.U32) («end» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (first : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some k =>
    let i ← count - 1#usize
    let p ← i - k
    let outside ←
      sign.first_outside_loop0_loop0 { start := 0#usize, «end» := 256#usize } v
        low «end» p 0#u32
    let pick ← lift (core.num.U32.wrapping_sub 0#u32 outside)
    let i1 ← lift (UScalar.cast .U32 p)
    let i2 ← lift (i1 &&& pick)
    let i3 ← lift (~~~ pick)
    let i4 ← lift (first &&& i3)
    let first1 ← lift (i2 ||| i4)
    ok (cont (iter1, first1))

/-- [nunatak_stateless::sign::first_outside]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.first_outside_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (count : Std.Usize) (low : Std.U32) («end» : Std.U32) (first : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, first1) => sign.first_outside_loop0.body v count low «end»
      iter1 first1)
    (iter, first)

/-- [nunatak_stateless::sign::first_outside]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.first_outside
  (v : Slice Std.U32) (count : Std.Usize) (low : Std.U32) («end» : Std.U32) :
  Result Std.U32
  := do
  let first ← lift (UScalar.cast .U32 count)
  sign.first_outside_loop0 { start := 0#usize, «end» := count } v count low
    «end» first

/-- [nunatak_stateless::sign::high_test]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.high_test (psi : Slice Std.U32) : Result (Option Std.Usize) := do
  let i ← params.T3_LOW
  let i1 ← params.T3_END
  let i2 ← sign.first_outside psi params.L i i1
  let i3 ← ct.open core.marker.CopyU32 i2
  let first ← lift (UScalar.cast .Usize i3)
  if first < params.L
  then ok (some first)
  else ok none

/-- [nunatak_stateless::sign::product]: loop body 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.product_loop0_loop0.body
  (v : Slice Std.U32) («from» : Std.Usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some j =>
    let i ← 256#usize * p
    let i1 ← «from» + i
    let i2 ← i1 + j
    let i3 ← Slice.index_usize v i2
    let a ← Array.update part j i3
    ok (cont (iter1, a))

/-- [nunatak_stateless::sign::product]: loop 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  («from» : Std.Usize) (p : Std.Usize) (part : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, part1) => sign.product_loop0_loop0.body v «from» p iter1
      part1)
    (iter, part)

/-- [nunatak_stateless::sign::product]: loop body 2:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.product_loop0_loop1.body
  (p : Std.Usize) (cs : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize cs j
    let i1 ← 256#usize * p
    let i2 ← i1 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i2
    let out1 := index_mut_back i
    ok (cont (iter1, out1))

/-- [nunatak_stateless::sign::product]: loop 2:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.product_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (p : Std.Usize) (cs : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.product_loop0_loop1.body p cs iter1 out1)
    (iter, out)

/-- [nunatak_stateless::sign::product]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.product_loop0.body
  (c_hat : Array Std.U32 256#usize) (v : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let part := Array.repeat 256#usize 0#u32
    let part1 ←
      sign.product_loop0_loop0 { start := 0#usize, «end» := 256#usize } v
        «from» p part
    let part2 ← mldsa.ring.ntt part1
    let cs ← mldsa.ring.multiply_out c_hat part2
    let out1 ←
      sign.product_loop0_loop1 { start := 0#usize, «end» := 256#usize } out p
        cs
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) part2
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) cs
    ok (cont (iter1, out1))

/-- [nunatak_stateless::sign::product]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.product_loop0
  (iter : core.ops.range.Range Std.Usize) (c_hat : Array Std.U32 256#usize)
  (v : Slice Std.U32) («from» : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.product_loop0.body c_hat v «from» iter1 out1)
    (iter, out)

/-- [nunatak_stateless::sign::product]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.product
  (c_hat : Array Std.U32 256#usize) (v : Slice Std.U32) («from» : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← 256#usize * count
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  sign.product_loop0 { start := 0#usize, «end» := count } c_hat v «from» out

/-- [nunatak_stateless::sign::transform]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.transform
  (c : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  mldsa.ring.ntt c

/-- [nunatak_stateless::sign::times_c]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.times_c
  (c : Array Std.U32 256#usize) (piece : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let c_hat ← sign.transform c
  let v ← sign.product c_hat piece 0#usize params.L
  let v1 ← sign.product c_hat piece params.NONCE_LEN params.K
  ok (v, v1)

/-- [nunatak_stateless::sign::above]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.above (a : Std.I32) (b : Std.I32) : Result Std.U32 := do
  let i ← lift (core.num.I32.wrapping_sub b a)
  let i1 ← lift (IScalar.hcast .U32 i)
  i1 >>> 31#i32

/-- [nunatak_stateless::sign::hints]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.hints_loop.body
  (psi2 : Slice Std.U32) (w1 : Slice Std.U8) (ct0 : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (count : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let i1 ← Slice.index_usize psi2 i
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← Slice.index_usize w1 i
    let i4 ← lift (UScalar.hcast .I32 i3)
    let i5 ← lift (core.num.I32.wrapping_add i2 i4)
    let i6 ← lift (UScalar.hcast .I32 params.G)
    let i7 ← 8#i32 * i6
    let y ← lift (core.num.I32.wrapping_sub i5 i7)
    let i8 ← lift (IScalar.cast .I32 params.HINT_UP)
    let i9 ← y + i8
    let i10 ← i9 >>> 4#i32
    let i11 ← Slice.index_usize ct0 i
    let up ← i10 + i11
    let i12 ← lift (IScalar.cast .I32 params.HINT_DOWN)
    let i13 ← i12 - y
    let i14 ← i13 >>> 4#i32
    let i15 ← -. i14
    let i16 ← Slice.index_usize ct0 i
    let down ← i15 + i16
    let i17 ← sign.above up params.GAMMA2
    let i18 ← -. params.GAMMA2
    let i19 ← sign.above down i18
    let i20 ← lift (1#u32 ^^^ i19)
    let i21 ← lift (i17 ||| i20)
    let count1 ← count + i21
    ok (cont (iter1, count1))

/-- [nunatak_stateless::sign::hints]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.hints_loop
  (iter : core.ops.range.Range Std.Usize) (psi2 : Slice Std.U32)
  (w1 : Slice Std.U8) (ct0 : Slice Std.I32) (count : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, count1) => sign.hints_loop.body psi2 w1 ct0 iter1 count1)
    (iter, count)

/-- [nunatak_stateless::sign::hints]:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[reducible]
def _root_.nunatak_stateless.sign.hints
  (psi2 : Slice Std.U32) (w1 : Slice Std.U8) (ct0 : Slice Std.I32) :
  Result Std.U32
  := do
  sign.hints_loop { start := 0#usize, «end» := params.COMMIT_LEN } psi2 w1 ct0
    0#u32

/-- [nunatak_stateless::sign::low_test]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.low_test
  (psi2 : Slice Std.U32) (w1 : Slice Std.U8) (ct0 : Slice Std.I32) :
  Result sign.Low
  := do
  let i ← params.T1_LOW
  let i1 ← params.T1_END
  let i2 ← sign.first_outside psi2 params.K i i1
  let i3 ← ct.open core.marker.CopyU32 i2
  let first ← lift (UScalar.cast .Usize i3)
  if first < params.K
  then ok (sign.Low.Window first)
  else
    let i4 ← sign.hints psi2 w1 ct0
    let i5 ← lift (UScalar.cast .U32 params.OMEGA)
    let i6 ← i5 + 1#u32
    let i7 ← sign.below i4 i6
    let i8 ← lift (1#u32 ^^^ i7)
    let i9 ← ct.open core.marker.CopyU32 i8
    if i9 = 1#u32
    then ok sign.Low.Hints
    else ok sign.Low.Pass

/-- [nunatak_stateless::sign::window_fails]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.window_fails (psi2_poly : Slice Std.U32) : Result Bool := do
  let i ← params.T1_LOW
  let i1 ← params.T1_END
  let i2 ← sign.first_outside psi2_poly 1#usize i i1
  let i3 ← ct.open core.marker.CopyU32 i2
  ok (i3 = 0#u32)

/-- [nunatak_stateless::sign::ct0]: loop body 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.ct0_loop0.body
  (t0 : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (lifted : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some i =>
    let i1 ← Slice.index_usize t0 i
    let i2 ← mldsa.ring.from_signed i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        lifted i
    let lifted1 := index_mut_back i2
    ok (cont (iter1, lifted1))

/-- [nunatak_stateless::sign::ct0]: loop 0:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.ct0_loop0
  (iter : core.ops.range.Range Std.Usize) (t0 : Slice Std.I32)
  (lifted : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, lifted1) => sign.ct0_loop0.body t0 iter1 lifted1)
    (iter, lifted)

/-- [nunatak_stateless::sign::ct0]: loop body 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.sign.ct0_loop1.body
  (p : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) p i
    let i2 ← mldsa.ring.centre i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::sign::ct0]: loop 1:
    Source: 'nunatak-stateless/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.sign.ct0_loop1
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, out1) => sign.ct0_loop1.body p iter1 out1)
    (iter, out)

/-- [nunatak_stateless::sign::ct0]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.ct0
  (c : Array Std.U32 256#usize) (t0 : Slice Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  let lifted ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let lifted1 ←
    sign.ct0_loop0 { start := 0#usize, «end» := params.COMMIT_LEN } t0 lifted
  let a ← sign.transform c
  let s := alloc.vec.Vec.deref lifted1
  let p ← sign.product a s 0#usize params.K
  let out ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.COMMIT_LEN
  sign.ct0_loop1 { start := 0#usize, «end» := params.COMMIT_LEN } p out

/-- [nunatak_stateless::sign::challenge]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.challenge
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U32 256#usize))
  := do
  let a ← sign.rows w1
  let s ← lift (Array.to_slice a)
  let hash ← mldsa.hash.commitment_hash mldsa.params.Set.MlDsa65 mu s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) hash
      { «end» := sign.C_TILDE_LEN }
  let c_tilde ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 := alloc.vec.Vec.deref c_tilde
  let c ← mldsa.sample.challenge mldsa.params.Set.MlDsa65 s2
  ok (c_tilde, c)

/-- [nunatak_stateless::sign::{impl core::cmp::PartialEq<nunatak_stateless::sign::Low> for nunatak_stateless::sign::Low}::eq]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.Low.Insts.CoreCmpPartialEqLow.eq
  (self : sign.Low) (other : sign.Low) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | sign.Low.Pass => ok true
    | sign.Low.Window __self_0 =>
      match other with
      | sign.Low.Pass => ok true
      | sign.Low.Window __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | sign.Low.Hints => ok true
    | sign.Low.Hints => ok true
  else ok false

/-- Trait implementation: [nunatak_stateless::sign::{impl core::cmp::PartialEq<nunatak_stateless::sign::Low> for nunatak_stateless::sign::Low}]
    Source: 'nunatak-stateless/src/sign.rs' -/
@[reducible]
impl_def sign.Low.Insts.CoreCmpPartialEqLow : core.cmp.PartialEq sign.Low
  sign.Low := {
  eq := sign.Low.Insts.CoreCmpPartialEqLow.eq
  ne := core.cmp.PartialEq.ne.trait_default sign.Low.Insts.CoreCmpPartialEqLow
}

/-- [nunatak_stateless::sign::{impl core::clone::Clone for nunatak_stateless::sign::Low}::clone]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.Low.Insts.CoreCloneClone.clone
  (self : sign.Low) : Result sign.Low := do
  ok self

/-- Trait implementation: [nunatak_stateless::sign::{impl core::clone::Clone for nunatak_stateless::sign::Low}]
    Source: 'nunatak-stateless/src/sign.rs' -/
@[reducible]
def _root_.nunatak_stateless.sign.Low.Insts.CoreCloneClone : core.clone.Clone sign.Low := {
  clone := sign.Low.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::sign::{impl core::marker::Copy for nunatak_stateless::sign::Low}]
    Source: 'nunatak-stateless/src/sign.rs' -/
@[reducible]
def _root_.nunatak_stateless.sign.Low.Insts.CoreMarkerCopy : core.marker.Copy sign.Low := {
  cloneInst := sign.Low.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::sign::{impl core::marker::StructuralPartialEq for nunatak_stateless::sign::Low}]
    Source: 'nunatak-stateless/src/sign.rs' -/
@[reducible]
def _root_.nunatak_stateless.sign.Low.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sign.Low := {
}

/-- [nunatak_stateless::sign::{impl core::cmp::Eq for nunatak_stateless::sign::Low}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/sign.rs' -/
def _root_.nunatak_stateless.sign.Low.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sign.Low) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::sign::{impl core::cmp::Eq for nunatak_stateless::sign::Low}]
    Source: 'nunatak-stateless/src/sign.rs' -/
@[reducible]
def _root_.nunatak_stateless.sign.Low.Insts.CoreCmpEq : core.cmp.Eq sign.Low := {
  partialEqInst := sign.Low.Insts.CoreCmpPartialEqLow
  assert_fields_are_eq := sign.Low.Insts.CoreCmpEq.assert_fields_are_eq
}

end nunatak_stateless
