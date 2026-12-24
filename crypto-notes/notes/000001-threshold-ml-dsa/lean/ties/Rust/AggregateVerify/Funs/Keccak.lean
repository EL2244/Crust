-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Keccak
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::shake::hw]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.hw (D : Std.Usize) : Result Std.Usize := do
  if D = 3#usize
  then ok 4#usize
  else ok 7#usize

/-- [aggregate_verify::shake::RC]
    Source: 'aggregate/verify/src/shake.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.shake.RC : Array Std.U64 24#usize :=
  Array.make 24#usize [
    1#u64, 32898#u64, 9223372036854808714#u64, 9223372039002292224#u64,
    32907#u64, 2147483649#u64, 9223372039002292353#u64,
    9223372036854808585#u64, 138#u64, 136#u64, 2147516425#u64, 2147483658#u64,
    2147516555#u64, 9223372036854775947#u64, 9223372036854808713#u64,
    9223372036854808579#u64, 9223372036854808578#u64, 9223372036854775936#u64,
    32778#u64, 9223372039002259466#u64, 9223372039002292353#u64,
    9223372036854808704#u64, 2147483649#u64, 9223372039002292232#u64
    ]

/-- [aggregate_verify::keccak::{impl aggregate_verify::keccak::Lanes for u64}::splat]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.U64.Insts.Aggregate_verifyKeccakLanes.splat
  (x : Std.U64) : Result Std.U64 := do
  ok x

/-- [aggregate_verify::keccak::{impl aggregate_verify::keccak::Lanes for u64}::chi]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.U64.Insts.Aggregate_verifyKeccakLanes.chi
  (a : Std.U64) (b : Std.U64) (c : Std.U64) : Result Std.U64 := do
  let i ← lift (~~~ b)
  let i1 ← lift (i &&& c)
  ok (a ^^^ i1)

/-- [aggregate_verify::keccak::{impl aggregate_verify::keccak::Lanes for u64}::rol]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.U64.Insts.Aggregate_verifyKeccakLanes.rol
  (L : Std.I32) (R : Std.I32) (a : Std.U64) : Result Std.U64 := do
  massert (L > 0#i32)
  massert (L < 64#i32)
  let i ← L + R
  massert (i = 64#i32)
  let i1 ← lift (IScalar.hcast .U32 L)
  ok (core.num.U64.rotate_left a i1)

/-- [aggregate_verify::keccak::{impl aggregate_verify::keccak::Lanes for u64}::xor5]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.U64.Insts.Aggregate_verifyKeccakLanes.xor5
  (a : Std.U64) (b : Std.U64) (c : Std.U64) (d : Std.U64) (e : Std.U64) :
  Result Std.U64
  := do
  let i ← lift (a ^^^ b)
  let i1 ← lift (i ^^^ c)
  let i2 ← lift (i1 ^^^ d)
  ok (i2 ^^^ e)

/-- [aggregate_verify::keccak::{impl aggregate_verify::keccak::Lanes for u64}::xor]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.U64.Insts.Aggregate_verifyKeccakLanes.xor
  (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  ok (a ^^^ b)

/-- Trait implementation: [aggregate_verify::keccak::{impl aggregate_verify::keccak::Lanes for u64}]
    Source: 'aggregate/verify/src/keccak.rs' -/
@[reducible]
def _root_.aggregate_verify.U64.Insts.Aggregate_verifyKeccakLanes : keccak.Lanes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  xor := U64.Insts.Aggregate_verifyKeccakLanes.xor
  xor5 := U64.Insts.Aggregate_verifyKeccakLanes.xor5
  rol := fun (L : Std.I32) (R : Std.I32) =>
    U64.Insts.Aggregate_verifyKeccakLanes.rol L R
  chi := U64.Insts.Aggregate_verifyKeccakLanes.chi
  splat := U64.Insts.Aggregate_verifyKeccakLanes.splat
}

/-- [aggregate_verify::keccak::rounds]: loop body 0:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.keccak.rounds_loop.body
  {T : Type} (LanesInst : keccak.Lanes T) (iter : core.slice.iter.Iter Std.U64)
  (a0 : T) (a1 : T) (a2 : T) (a3 : T) (a4 : T) (a5 : T) (a6 : T) (a7 : T)
  (a8 : T) (a9 : T) (a10 : T) (a11 : T) (a12 : T) (a13 : T) (a14 : T) 
  (a15 : T) (a16 : T) (a17 : T) (a18 : T) (a19 : T) (a20 : T) (a21 : T)
  (a22 : T) (a23 : T) (a24 : T) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × T × T × T × T × T × T ×
    T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T)
    (T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T
    × T × T × T × T × T × T))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none =>
    ok (done (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      a15, a16, a17, a18, a19, a20, a21, a22, a23, a24))
  | some k =>
    let c0 ← LanesInst.xor5 a0 a5 a10 a15 a20
    let c1 ← LanesInst.xor5 a1 a6 a11 a16 a21
    let c2 ← LanesInst.xor5 a2 a7 a12 a17 a22
    let c3 ← LanesInst.xor5 a3 a8 a13 a18 a23
    let c4 ← LanesInst.xor5 a4 a9 a14 a19 a24
    let t ← LanesInst.rol 1#i32 63#i32 c1
    let d0 ← LanesInst.xor c4 t
    let t1 ← LanesInst.rol 1#i32 63#i32 c2
    let d1 ← LanesInst.xor c0 t1
    let t2 ← LanesInst.rol 1#i32 63#i32 c3
    let d2 ← LanesInst.xor c1 t2
    let t3 ← LanesInst.rol 1#i32 63#i32 c4
    let d3 ← LanesInst.xor c2 t3
    let t4 ← LanesInst.rol 1#i32 63#i32 c0
    let d4 ← LanesInst.xor c3 t4
    let b00 ← LanesInst.xor a0 d0
    let t5 ← LanesInst.xor a6 d1
    let b01 ← LanesInst.rol 44#i32 20#i32 t5
    let t6 ← LanesInst.xor a12 d2
    let b02 ← LanesInst.rol 43#i32 21#i32 t6
    let t7 ← LanesInst.xor a18 d3
    let b03 ← LanesInst.rol 21#i32 43#i32 t7
    let t8 ← LanesInst.xor a24 d4
    let b04 ← LanesInst.rol 14#i32 50#i32 t8
    let t9 ← LanesInst.xor a3 d3
    let b10 ← LanesInst.rol 28#i32 36#i32 t9
    let t10 ← LanesInst.xor a9 d4
    let b11 ← LanesInst.rol 20#i32 44#i32 t10
    let t11 ← LanesInst.xor a10 d0
    let b12 ← LanesInst.rol 3#i32 61#i32 t11
    let t12 ← LanesInst.xor a16 d1
    let b13 ← LanesInst.rol 45#i32 19#i32 t12
    let t13 ← LanesInst.xor a22 d2
    let b14 ← LanesInst.rol 61#i32 3#i32 t13
    let t14 ← LanesInst.xor a1 d1
    let b20 ← LanesInst.rol 1#i32 63#i32 t14
    let t15 ← LanesInst.xor a7 d2
    let b21 ← LanesInst.rol 6#i32 58#i32 t15
    let t16 ← LanesInst.xor a13 d3
    let b22 ← LanesInst.rol 25#i32 39#i32 t16
    let t17 ← LanesInst.xor a19 d4
    let b23 ← LanesInst.rol 8#i32 56#i32 t17
    let t18 ← LanesInst.xor a20 d0
    let b24 ← LanesInst.rol 18#i32 46#i32 t18
    let t19 ← LanesInst.xor a4 d4
    let b30 ← LanesInst.rol 27#i32 37#i32 t19
    let t20 ← LanesInst.xor a5 d0
    let b31 ← LanesInst.rol 36#i32 28#i32 t20
    let t21 ← LanesInst.xor a11 d1
    let b32 ← LanesInst.rol 10#i32 54#i32 t21
    let t22 ← LanesInst.xor a17 d2
    let b33 ← LanesInst.rol 15#i32 49#i32 t22
    let t23 ← LanesInst.xor a23 d3
    let b34 ← LanesInst.rol 56#i32 8#i32 t23
    let t24 ← LanesInst.xor a2 d2
    let b40 ← LanesInst.rol 62#i32 2#i32 t24
    let t25 ← LanesInst.xor a8 d3
    let b41 ← LanesInst.rol 55#i32 9#i32 t25
    let t26 ← LanesInst.xor a14 d4
    let b42 ← LanesInst.rol 39#i32 25#i32 t26
    let t27 ← LanesInst.xor a15 d0
    let b43 ← LanesInst.rol 41#i32 23#i32 t27
    let t28 ← LanesInst.xor a21 d1
    let b44 ← LanesInst.rol 2#i32 62#i32 t28
    let t29 ← LanesInst.chi b00 b01 b02
    let t30 ← LanesInst.splat k
    let a01 ← LanesInst.xor t29 t30
    let a110 ← LanesInst.chi b01 b02 b03
    let a25 ← LanesInst.chi b02 b03 b04
    let a31 ← LanesInst.chi b03 b04 b00
    let a41 ← LanesInst.chi b04 b00 b01
    let a51 ← LanesInst.chi b10 b11 b12
    let a61 ← LanesInst.chi b11 b12 b13
    let a71 ← LanesInst.chi b12 b13 b14
    let a81 ← LanesInst.chi b13 b14 b10
    let a91 ← LanesInst.chi b14 b10 b11
    let a101 ← LanesInst.chi b20 b21 b22
    let a111 ← LanesInst.chi b21 b22 b23
    let a121 ← LanesInst.chi b22 b23 b24
    let a131 ← LanesInst.chi b23 b24 b20
    let a141 ← LanesInst.chi b24 b20 b21
    let a151 ← LanesInst.chi b30 b31 b32
    let a161 ← LanesInst.chi b31 b32 b33
    let a171 ← LanesInst.chi b32 b33 b34
    let a181 ← LanesInst.chi b33 b34 b30
    let a191 ← LanesInst.chi b34 b30 b31
    let a201 ← LanesInst.chi b40 b41 b42
    let a211 ← LanesInst.chi b41 b42 b43
    let a221 ← LanesInst.chi b42 b43 b44
    let a231 ← LanesInst.chi b43 b44 b40
    let a241 ← LanesInst.chi b44 b40 b41
    ok (cont (iter1, a01, a110, a25, a31, a41, a51, a61, a71, a81, a91, a101,
      a111, a121, a131, a141, a151, a161, a171, a181, a191, a201, a211, a221,
      a231, a241))

/-- [aggregate_verify::keccak::rounds]: loop 0:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop]
def _root_.aggregate_verify.keccak.rounds_loop
  {T : Type} (LanesInst : keccak.Lanes T) (iter : core.slice.iter.Iter Std.U64)
  (a0 : T) (a1 : T) (a2 : T) (a3 : T) (a4 : T) (a5 : T) (a6 : T) (a7 : T)
  (a8 : T) (a9 : T) (a10 : T) (a11 : T) (a12 : T) (a13 : T) (a14 : T) 
  (a15 : T) (a16 : T) (a17 : T) (a18 : T) (a19 : T) (a20 : T) (a21 : T)
  (a22 : T) (a23 : T) (a24 : T) :
  Result (T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T × T
    × T × T × T × T × T × T × T)
  := do
  loop
    (fun (iter1, a01, a110, a25, a31, a41, a51, a61, a71, a81, a91, a101, a111,
      a121, a131, a141, a151, a161, a171, a181, a191, a201, a211, a221, a231,
      a241) => keccak.rounds_loop.body LanesInst iter1 a01 a110 a25 a31 a41 a51
      a61 a71 a81 a91 a101 a111 a121 a131 a141 a151 a161 a171 a181 a191 a201
      a211 a221 a231 a241)
    (iter, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
      a15, a16, a17, a18, a19, a20, a21, a22, a23, a24)

/-- [aggregate_verify::keccak::rounds]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.rounds
  {T : Type} (LanesInst : keccak.Lanes T) (s : Array T 25#usize)
  (rc : Slice Std.U64) :
  Result (Array T 25#usize)
  := do
  let a0 ← Array.index_usize s 0#usize
  let a1 ← Array.index_usize s 1#usize
  let a2 ← Array.index_usize s 2#usize
  let a3 ← Array.index_usize s 3#usize
  let a4 ← Array.index_usize s 4#usize
  let a5 ← Array.index_usize s 5#usize
  let a6 ← Array.index_usize s 6#usize
  let a7 ← Array.index_usize s 7#usize
  let a8 ← Array.index_usize s 8#usize
  let a9 ← Array.index_usize s 9#usize
  let a10 ← Array.index_usize s 10#usize
  let a11 ← Array.index_usize s 11#usize
  let a12 ← Array.index_usize s 12#usize
  let a13 ← Array.index_usize s 13#usize
  let a14 ← Array.index_usize s 14#usize
  let a15 ← Array.index_usize s 15#usize
  let a16 ← Array.index_usize s 16#usize
  let a17 ← Array.index_usize s 17#usize
  let a18 ← Array.index_usize s 18#usize
  let a19 ← Array.index_usize s 19#usize
  let a20 ← Array.index_usize s 20#usize
  let a21 ← Array.index_usize s 21#usize
  let a22 ← Array.index_usize s 22#usize
  let a23 ← Array.index_usize s 23#usize
  let a24 ← Array.index_usize s 24#usize
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter rc
  let (a01, a110, a25, a31, a41, a51, a61, a71, a81, a91, a101, a111, a121,
    a131, a141, a151, a161, a171, a181, a191, a201, a211, a221, a231, a241) ←
    keccak.rounds_loop LanesInst iter a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
  ok
    (Array.make 25#usize [
      a01, a110, a25, a31, a41, a51, a61, a71, a81, a91, a101, a111, a121,
      a131, a141, a151, a161, a171, a181, a191, a201, a211, a221, a231, a241
      ])

/-- [aggregate_verify::keccak::permute]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.permute
  (s : Array Std.U64 25#usize) (n : Std.Usize) :
  Result (Array Std.U64 25#usize)
  := do
  let i ← 24#usize - n
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) shake.RC
      { start := i }
  keccak.rounds U64.Insts.Aggregate_verifyKeccakLanes s s1

/-- [aggregate_verify::shake::keccak_p]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.keccak_p
  (s : Array Std.U64 25#usize) (n : Std.Usize) :
  Result (Array Std.U64 25#usize)
  := do
  keccak.permute s n

/-- [aggregate_verify::shake::RATE]
    Source: 'aggregate/verify/src/shake.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.shake.RATE : Std.Usize := 17#usize

/-- [aggregate_verify::shake::squeeze]: loop body 0:
    Source: 'aggregate/verify/src/shake.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.shake.squeeze_loop.body
  (s : Array Std.U64 25#usize) (out : Slice Std.U64) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 25#usize) × (Slice Std.U64) × Std.Usize)
    (Slice Std.U64))
  := do
  let i1 := Slice.len out
  if i < i1
  then
    let i2 := Slice.len out
    let i3 ← i2 - i
    let n ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i3 shake.RATE
    let i4 ← i + n
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
        { start := i, «end» := i4 }
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) s
        { «end» := n }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
    let i5 ← i + n
    let out1 := index_mut_back s3
    let i6 := Slice.len out1
    if i5 < i6
    then let s4 ← shake.keccak_p s 24#usize
         ok (cont (s4, out1, i5))
    else ok (cont (s, out1, i5))
  else ok (done out)

/-- [aggregate_verify::shake::squeeze]: loop 0:
    Source: 'aggregate/verify/src/shake.rs' -/
@[rust_loop]
def _root_.aggregate_verify.shake.squeeze_loop
  (s : Array Std.U64 25#usize) (out : Slice Std.U64) (i : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (s1, out1, i1) => shake.squeeze_loop.body s1 out1 i1)
    (s, out, i)

/-- [aggregate_verify::shake::squeeze]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.squeeze
  (s : Array Std.U64 25#usize) («at» : Std.Usize) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← «at» % 8#usize
  let i1 ← 8#usize * i
  let i2 ← 31#u64 <<< i1
  let i3 ← «at» / 8#usize
  let i4 ← Array.index_usize s i3
  let i5 ← lift (i4 ^^^ i2)
  let s1 ← Array.update s i3 i5
  let i6 ← 128#u64 <<< 56#i32
  let i7 ← shake.RATE - 1#usize
  let i8 ← Array.index_usize s1 i7
  let i9 ← lift (i8 ^^^ i6)
  let s2 ← Array.update s1 i7 i9
  let s3 ← shake.keccak_p s2 24#usize
  shake.squeeze_loop s3 out 0#usize

/-- [aggregate_verify::shake::absorb_bytes]: loop body 0:
    Source: 'aggregate/verify/src/shake.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.shake.absorb_bytes_loop.body
  (b : Slice Std.U8) (s : Array Std.U64 25#usize) («at» : Std.Usize)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 25#usize) × Std.Usize × Std.Usize)
    ((Array Std.U64 25#usize) × Std.Usize))
  := do
  let i1 := Slice.len b
  if i < i1
  then
    let b1 ← core.num.Usize.is_multiple_of «at» 8#usize
    let (s1, at1, i2) ←
      if b1
      then
        do
        let i3 := Slice.len b
        let i4 ← i3 - i
        if i4 >= 8#usize
        then
          let i5 ← i + 8#usize
          let c ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := i, «end» := i5 }
          let i6 ← Slice.index_usize c 0#usize
          let i7 ← Slice.index_usize c 1#usize
          let i8 ← Slice.index_usize c 2#usize
          let i9 ← Slice.index_usize c 3#usize
          let i10 ← Slice.index_usize c 4#usize
          let i11 ← Slice.index_usize c 5#usize
          let i12 ← Slice.index_usize c 6#usize
          let i13 ← Slice.index_usize c 7#usize
          let i14 ←
            lift (core.num.U64.from_le_bytes
              (Array.make 8#usize [ i6, i7, i8, i9, i10, i11, i12, i13 ]))
          let i15 ← «at» / 8#usize
          let i16 ← Array.index_usize s i15
          let i17 ← lift (i16 ^^^ i14)
          let a ← Array.update s i15 i17
          let at2 ← «at» + 8#usize
          let i18 ← i + 8#usize
          ok (a, at2, i18)
        else
          let i5 ← Slice.index_usize b i
          let i6 ← lift (UScalar.cast .U64 i5)
          let i7 ← «at» % 8#usize
          let i8 ← 8#usize * i7
          let i9 ← i6 <<< i8
          let i10 ← «at» / 8#usize
          let i11 ← Array.index_usize s i10
          let i12 ← lift (i11 ^^^ i9)
          let a ← Array.update s i10 i12
          let at2 ← «at» + 1#usize
          let i13 ← i + 1#usize
          ok (a, at2, i13)
      else
        do
        let i3 ← Slice.index_usize b i
        let i4 ← lift (UScalar.cast .U64 i3)
        let i5 ← «at» % 8#usize
        let i6 ← 8#usize * i5
        let i7 ← i4 <<< i6
        let i8 ← «at» / 8#usize
        let i9 ← Array.index_usize s i8
        let i10 ← lift (i9 ^^^ i7)
        let a ← Array.update s i8 i10
        let at2 ← «at» + 1#usize
        let i11 ← i + 1#usize
        ok (a, at2, i11)
    let i3 ← 8#usize * shake.RATE
    if at1 = i3
    then let s2 ← shake.keccak_p s1 24#usize
         ok (cont (s2, 0#usize, i2))
    else ok (cont (s1, at1, i2))
  else ok (done (s, «at»))

/-- [aggregate_verify::shake::absorb_bytes]: loop 0:
    Source: 'aggregate/verify/src/shake.rs' -/
@[rust_loop]
def _root_.aggregate_verify.shake.absorb_bytes_loop
  (s : Array Std.U64 25#usize) («at» : Std.Usize) (b : Slice Std.U8)
  (i : Std.Usize) :
  Result ((Array Std.U64 25#usize) × Std.Usize)
  := do
  loop
    (fun (s1, at1, i1) => shake.absorb_bytes_loop.body b s1 at1 i1)
    (s, «at», i)

/-- [aggregate_verify::shake::absorb_bytes]:
    Source: 'aggregate/verify/src/shake.rs' -/
@[reducible]
def _root_.aggregate_verify.shake.absorb_bytes
  (s : Array Std.U64 25#usize) («at» : Std.Usize) (b : Slice Std.U8) :
  Result ((Array Std.U64 25#usize) × Std.Usize)
  := do
  shake.absorb_bytes_loop s «at» b 0#usize

/-- [aggregate_verify::shake::shake256_of]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.shake256_of
  (input : Slice Std.U8) (out : Slice Std.U64) : Result (Slice Std.U64) := do
  let s := Array.repeat 25#usize 0#u64
  let (s1, «at») ← shake.absorb_bytes s 0#usize input
  shake.squeeze s1 «at» out

/-- [aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::words]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.Digest.words
  {D : Std.Usize} (self : shake.Digest D) : Result (Slice Std.U64) := do
  let i ← shake.hw D
  core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) self { «end» := i }

/-- [aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{impl core::ops::function::FnMut<(usize,), u64> for aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{closure}<'_0, D>}::call_mut]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.Digest.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  {D : Std.Usize} (c : shake.Digest.new.closure D) (tupled_args : Std.Usize) :
  Result (Std.U64 × (shake.Digest.new.closure D))
  := do
  let i ← shake.hw D
  if tupled_args < i
  then let i1 ← Slice.index_usize c tupled_args
       ok (i1, c)
  else ok (0#u64, c)

/-- [aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{impl core::ops::function::FnOnce<(usize,), u64> for aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{closure}<'_0, D>}::call_once]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.Digest.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
  {D : Std.Usize} (c : shake.Digest.new.closure D) (i : Std.Usize) :
  Result Std.U64
  := do
  let (i1, _) ←
    shake.Digest.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut c
      i
  ok i1

/-- Trait implementation: [aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{impl core::ops::function::FnOnce<(usize,), u64> for aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{closure}<'_0, D>}]
    Source: 'aggregate/verify/src/shake.rs' -/
@[reducible]
def _root_.aggregate_verify.shake.Digest.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 (D :
  Std.Usize) : core.ops.function.FnOnce (shake.Digest.new.closure D) Std.Usize
  Std.U64 := {
  call_once :=
    shake.Digest.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
}

/-- Trait implementation: [aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{impl core::ops::function::FnMut<(usize,), u64> for aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{closure}<'_0, D>}]
    Source: 'aggregate/verify/src/shake.rs' -/
@[reducible]
def _root_.aggregate_verify.shake.Digest.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (D :
  Std.Usize) : core.ops.function.FnMut (shake.Digest.new.closure D) Std.Usize
  Std.U64 := {
  FnOnceInst :=
    shake.Digest.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 D
  call_mut :=
    shake.Digest.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
}

/-- [aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.Digest.new
  (D : Std.Usize) (w : Slice Std.U64) : Result (shake.Digest D) := do
  let a ←
    core.array.from_fn 8#usize
      (shake.Digest.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 D) w
  ok a

/-- [aggregate_verify::shake::keccak12]:
    Source: 'aggregate/verify/src/shake.rs' -/
def _root_.aggregate_verify.shake.keccak12
  (s : Array Std.U64 25#usize) : Result (Array Std.U64 25#usize) := do
  shake.keccak_p s 12#usize

/-- [aggregate_verify::keccak::permute_state]: loop body 0:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.keccak.permute_state_loop0.body
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some w =>
    let a1 ← Array.index_usize s w
    let i ← Array.index_usize a1 k
    let a2 ← Array.update a w i
    ok (cont (iter1, a2))

/-- [aggregate_verify::keccak::permute_state]: loop 0:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop]
def _root_.aggregate_verify.keccak.permute_state_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (a : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, a1) => keccak.permute_state_loop0.body s k iter1 a1)
    (iter, a)

/-- [aggregate_verify::keccak::permute_state]: loop body 1:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.keccak.permute_state_loop1.body
  (k : Std.Usize) (a : Array Std.U64 25#usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 25#usize)) (Array (Array Std.U64 8#usize) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some w =>
    let i ← Array.index_usize a w
    let (a1, index_mut_back) ← Array.index_mut_usize s w
    let a2 ← Array.update a1 k i
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [aggregate_verify::keccak::permute_state]: loop 1:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop]
def _root_.aggregate_verify.keccak.permute_state_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (a : Array Std.U64 25#usize) :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  loop
    (fun (iter1, s1) => keccak.permute_state_loop1.body k a iter1 s1)
    (iter, s)

/-- [aggregate_verify::keccak::permute_state]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.permute_state
  (s : Array (Array Std.U64 8#usize) 25#usize) (k : Std.Usize)
  (rc : Slice Std.U64) :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  let a := Array.repeat 25#usize 0#u64
  let a1 ←
    keccak.permute_state_loop0 { start := 0#usize, «end» := 25#usize } s k a
  let a2 ← keccak.rounds U64.Insts.Aggregate_verifyKeccakLanes a1 rc
  keccak.permute_state_loop1 { start := 0#usize, «end» := 25#usize } s k a2

/-- [aggregate_verify::keccak::permute_on]: loop body 0:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.keccak.permute_on_loop.body
  (live : Std.U8) (rc : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 25#usize)) (Array (Array Std.U64 8#usize) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k =>
    let i ← live >>> k
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then let s1 ← keccak.permute_state s k rc
         ok (cont (iter1, s1))
    else ok (cont (iter1, s))

/-- [aggregate_verify::keccak::permute_on]: loop 0:
    Source: 'aggregate/verify/src/keccak.rs' -/
@[rust_loop]
def _root_.aggregate_verify.keccak.permute_on_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 8#usize) 25#usize) (live : Std.U8)
  (rc : Slice Std.U64) :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  loop
    (fun (iter1, s1) => keccak.permute_on_loop.body live rc iter1 s1)
    (iter, s)

/-- [aggregate_verify::keccak::permute_on]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.permute_on
  (path : keccak.Path) (s : Array (Array Std.U64 8#usize) 25#usize)
  (live : Std.U8) (n : Std.Usize) :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  massert (n <= 24#usize)
  let i ← 24#usize - n
  let rc ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) shake.RC
      { start := i }
  keccak.permute_on_loop { start := 0#usize, «end» := 8#usize } s live rc

/-- [aggregate_verify::keccak::path]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.path : Result Std.U8 := do
  ok 1#u8

/-- [aggregate_verify::keccak::{aggregate_verify::keccak::Path}::current]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.Path.current : Result keccak.Path := do
  let i ← keccak.path
  ok i

/-- [aggregate_verify::keccak::permute_wide]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.permute_wide
  (s : Array (Array Std.U64 8#usize) 25#usize) (live : Std.U8) (n : Std.Usize)
  :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  let p ← keccak.Path.current
  keccak.permute_on p s live n

/-- [aggregate_verify::keccak::permute_four]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.permute_four
  (s : Array (Array Std.U64 8#usize) 25#usize) (live : Std.U8) (n : Std.Usize)
  :
  Result (Array (Array Std.U64 8#usize) 25#usize)
  := do
  let i ← lift (live &&& 15#u8)
  keccak.permute_wide s i n

/-- [aggregate_verify::keccak::permute_one]:
    Source: 'aggregate/verify/src/keccak.rs' -/
def _root_.aggregate_verify.keccak.permute_one
  (s : Array Std.U64 25#usize) (n : Std.Usize) :
  Result (Array Std.U64 25#usize)
  := do
  keccak.permute s n

/-- [aggregate_verify::shake::RHO]
    Source: 'aggregate/verify/src/shake.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.shake.RHO : Array Std.U32 25#usize :=
  Array.make 25#usize [
    0#u32, 1#u32, 62#u32, 28#u32, 27#u32, 36#u32, 44#u32, 6#u32, 55#u32,
    20#u32, 3#u32, 10#u32, 43#u32, 25#u32, 39#u32, 41#u32, 45#u32, 15#u32,
    21#u32, 8#u32, 18#u32, 2#u32, 61#u32, 56#u32, 14#u32
    ]

end aggregate_verify
