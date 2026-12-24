-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::keccak::store]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.store
  (out : Slice Std.U8) («at» : Std.Usize) (lane : Std.U64) :
  Result (Slice Std.U8)
  := do
  let i ← «at» + 8#usize
  let (b, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
      { start := «at», «end» := i }
  let i1 ← lift (UScalar.cast .U8 lane)
  let b1 ← Slice.update b 0#usize i1
  let i2 ← lane >>> 8#i32
  let i3 ← lift (UScalar.cast .U8 i2)
  let b2 ← Slice.update b1 1#usize i3
  let i4 ← lane >>> 16#i32
  let i5 ← lift (UScalar.cast .U8 i4)
  let b3 ← Slice.update b2 2#usize i5
  let i6 ← lane >>> 24#i32
  let i7 ← lift (UScalar.cast .U8 i6)
  let b4 ← Slice.update b3 3#usize i7
  let i8 ← lane >>> 32#i32
  let i9 ← lift (UScalar.cast .U8 i8)
  let b5 ← Slice.update b4 4#usize i9
  let i10 ← lane >>> 40#i32
  let i11 ← lift (UScalar.cast .U8 i10)
  let b6 ← Slice.update b5 5#usize i11
  let i12 ← lane >>> 48#i32
  let i13 ← lift (UScalar.cast .U8 i12)
  let b7 ← Slice.update b6 6#usize i13
  let i14 ← lane >>> 56#i32
  let i15 ← lift (UScalar.cast .U8 i14)
  let b8 ← Slice.update b7 7#usize i15
  ok (index_mut_back b8)

/-- [mldsa::keccak::RHO]
    Source: 'common/mldsa/src/keccak.rs' -/
@[global_simps, irreducible]
def _root_.mldsa.keccak.RHO : Array Std.U32 25#usize :=
  Array.make 25#usize [
    0#u32, 1#u32, 62#u32, 28#u32, 27#u32, 36#u32, 44#u32, 6#u32, 55#u32,
    20#u32, 3#u32, 10#u32, 43#u32, 25#u32, 39#u32, 41#u32, 45#u32, 15#u32,
    21#u32, 8#u32, 18#u32, 2#u32, 61#u32, 56#u32, 14#u32
    ]

/-- [mldsa::keccak::keccak_row]: loop body 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.keccak_row_loop0.body
  (a : Array Std.U64 25#usize) (d : Array Std.U64 5#usize) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some x =>
    let i ← 3#usize * y
    let i1 ← x + i
    let «from» ← i1 % 5#usize
    let i2 ← 5#usize * x
    let i3 ← «from» + i2
    let i4 ← Array.index_usize a i3
    let i5 ← Array.index_usize d «from»
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← 5#usize * x
    let i8 ← «from» + i7
    let i9 ← Array.index_usize keccak.RHO i8
    let i10 ← lift (core.num.U64.rotate_left i6 i9)
    let a1 ← Array.update b x i10
    ok (cont (iter1, a1))

/-- [mldsa::keccak::keccak_row]: loop 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.keccak_row_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (d : Array Std.U64 5#usize) (y : Std.Usize) (b : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, b1) => keccak.keccak_row_loop0.body a d y iter1 b1)
    (iter, b)

/-- [mldsa::keccak::keccak_row]: loop body 1:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.keccak_row_loop1.body
  (y : Std.Usize) (b : Array Std.U64 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Array.index_usize b x
    let i1 ← x + 1#usize
    let i2 ← i1 % 5#usize
    let i3 ← Array.index_usize b i2
    let i4 ← lift (~~~ i3)
    let i5 ← x + 2#usize
    let i6 ← i5 % 5#usize
    let i7 ← Array.index_usize b i6
    let i8 ← lift (i4 &&& i7)
    let i9 ← 5#usize * y
    let i10 ← x + i9
    let i11 ← lift (i ^^^ i8)
    let a ← Array.update out i10 i11
    ok (cont (iter1, a))

/-- [mldsa::keccak::keccak_row]: loop 1:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.keccak_row_loop1
  (iter : core.ops.range.Range Std.Usize) (y : Std.Usize)
  (out : Array Std.U64 25#usize) (b : Array Std.U64 5#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, out1) => keccak.keccak_row_loop1.body y b iter1 out1)
    (iter, out)

/-- [mldsa::keccak::keccak_row]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.keccak_row
  (a : Array Std.U64 25#usize) (d : Array Std.U64 5#usize) (y : Std.Usize)
  (out : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  let b := Array.repeat 5#usize 0#u64
  let b1 ←
    keccak.keccak_row_loop0 { start := 0#usize, «end» := 5#usize } a d y b
  keccak.keccak_row_loop1 { start := 0#usize, «end» := 5#usize } y out b1

/-- [mldsa::keccak::keccak_round]: loop body 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.keccak_round_loop0.body
  (a : Array Std.U64 25#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some x =>
    let i ← Array.index_usize a x
    let i1 ← x + 5#usize
    let i2 ← Array.index_usize a i1
    let i3 ← lift (i ^^^ i2)
    let i4 ← x + 10#usize
    let i5 ← Array.index_usize a i4
    let i6 ← lift (i3 ^^^ i5)
    let i7 ← x + 15#usize
    let i8 ← Array.index_usize a i7
    let i9 ← lift (i6 ^^^ i8)
    let i10 ← x + 20#usize
    let i11 ← Array.index_usize a i10
    let i12 ← lift (i9 ^^^ i11)
    let a1 ← Array.update c x i12
    ok (cont (iter1, a1))

/-- [mldsa::keccak::keccak_round]: loop 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.keccak_round_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (c : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, c1) => keccak.keccak_round_loop0.body a iter1 c1)
    (iter, c)

/-- [mldsa::keccak::keccak_round]: loop body 1:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.keccak_round_loop1.body
  (c : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (d : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some x =>
    let i ← x + 4#usize
    let i1 ← i % 5#usize
    let i2 ← Array.index_usize c i1
    let i3 ← x + 1#usize
    let i4 ← i3 % 5#usize
    let i5 ← Array.index_usize c i4
    let i6 ← lift (core.num.U64.rotate_left i5 1#u32)
    let i7 ← lift (i2 ^^^ i6)
    let a ← Array.update d x i7
    ok (cont (iter1, a))

/-- [mldsa::keccak::keccak_round]: loop 1:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.keccak_round_loop1
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U64 5#usize)
  (d : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, d1) => keccak.keccak_round_loop1.body c iter1 d1)
    (iter, d)

/-- [mldsa::keccak::keccak_round]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.keccak_round
  (a : Array Std.U64 25#usize) (rc : Std.U64) (out : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  let c := Array.repeat 5#usize 0#u64
  let c1 ← keccak.keccak_round_loop0 { start := 0#usize, «end» := 5#usize } a c
  let d := Array.repeat 5#usize 0#u64
  let d1 ←
    keccak.keccak_round_loop1 { start := 0#usize, «end» := 5#usize } c1 d
  let out1 ← keccak.keccak_row a d1 0#usize out
  let out2 ← keccak.keccak_row a d1 1#usize out1
  let out3 ← keccak.keccak_row a d1 2#usize out2
  let out4 ← keccak.keccak_row a d1 3#usize out3
  let out5 ← keccak.keccak_row a d1 4#usize out4
  let i ← Array.index_usize out5 0#usize
  let i1 ← lift (i ^^^ rc)
  Array.update out5 0#usize i1

/-- [mldsa::keccak::RC]
    Source: 'common/mldsa/src/keccak.rs' -/
@[global_simps, irreducible]
def _root_.mldsa.keccak.RC : Array Std.U64 24#usize :=
  Array.make 24#usize [
    1#u64, 32898#u64, 9223372036854808714#u64, 9223372039002292224#u64,
    32907#u64, 2147483649#u64, 9223372039002292353#u64,
    9223372036854808585#u64, 138#u64, 136#u64, 2147516425#u64, 2147483658#u64,
    2147516555#u64, 9223372036854775947#u64, 9223372036854808713#u64,
    9223372036854808579#u64, 9223372036854808578#u64, 9223372036854775936#u64,
    32778#u64, 9223372039002259466#u64, 9223372039002292353#u64,
    9223372036854808704#u64, 2147483649#u64, 9223372039002292232#u64
    ]

/-- [mldsa::keccak::keccak_p]: loop body 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.keccak_p_loop.body
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (e : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize) × (Array Std.U64 25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize keccak.RC i1
    let e1 ← keccak.keccak_round a i2 e
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize keccak.RC i4
    let a1 ← keccak.keccak_round e1 i5 a
    ok (cont (iter1, a1, e1))

/-- [mldsa::keccak::keccak_p]: loop 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.keccak_p_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
  (e : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, a1, e1) => keccak.keccak_p_loop.body iter1 a1 e1)
    (iter, a, e)

/-- [mldsa::keccak::keccak_p]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.keccak_p
  (a : Array Std.U64 25#usize) (rounds : Std.Usize) :
  Result (Array Std.U64 25#usize)
  := do
  let e := Array.repeat 25#usize 0#u64
  let i ← rounds % 2#usize
  let (a1, e1) ←
    if i = 1#usize
    then
      do
      let i1 ← 24#usize - rounds
      let i2 ← Array.index_usize keccak.RC i1
      let e2 ← keccak.keccak_round a i2 e
      ok (e2, e2)
    else ok (a, e)
  let i1 ← rounds / 2#usize
  let i2 ← 12#usize - i1
  keccak.keccak_p_loop { start := i2, «end» := 12#usize } a1 e1

/-- [mldsa::keccak::{mldsa::keccak::Stream}::squeeze]: loop body 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.Stream.squeeze_loop.body
  (self : keccak.Stream) (out : Slice Std.U8) («at» : Std.Usize) :
  Result (ControlFlow (keccak.Stream × (Slice Std.U8) × Std.Usize)
    (keccak.Stream × (Slice Std.U8)))
  := do
  let i := Slice.len out
  if «at» < i
  then
    let (a, i1) ←
      if self.pos = self.rate
      then do
           let a1 ← keccak.keccak_p self.state self.rounds
           ok (a1, 0#usize)
      else ok (self.state, self.pos)
    let i2 ← i1 % 8#usize
    if i2 = 0#usize
    then
      let i3 := Slice.len out
      let i4 ← i3 - «at»
      if i4 >= 8#usize
      then
        let i5 ← i1 / 8#usize
        let i6 ← Array.index_usize a i5
        let out1 ← keccak.store out «at» i6
        let at1 ← «at» + 8#usize
        let i7 ← i1 + 8#usize
        ok (cont ({ self with state := a, pos := i7 }, out1, at1))
      else
        let i5 ← i1 / 8#usize
        let i6 ← Array.index_usize a i5
        let i7 ← i1 % 8#usize
        let i8 ← 8#usize * i7
        let i9 ← i6 >>> i8
        let i10 ← lift (UScalar.cast .U8 i9)
        let s ← Slice.update out «at» i10
        let at1 ← «at» + 1#usize
        let i11 ← i1 + 1#usize
        ok (cont ({ self with state := a, pos := i11 }, s, at1))
    else
      let i3 ← i1 / 8#usize
      let i4 ← Array.index_usize a i3
      let i5 ← i1 % 8#usize
      let i6 ← 8#usize * i5
      let i7 ← i4 >>> i6
      let i8 ← lift (UScalar.cast .U8 i7)
      let s ← Slice.update out «at» i8
      let at1 ← «at» + 1#usize
      let i9 ← i1 + 1#usize
      ok (cont ({ self with state := a, pos := i9 }, s, at1))
  else ok (done (self, out))

/-- [mldsa::keccak::{mldsa::keccak::Stream}::squeeze]: loop 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.Stream.squeeze_loop
  (self : keccak.Stream) (out : Slice Std.U8) («at» : Std.Usize) :
  Result (keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (self1, out1, at1) => keccak.Stream.squeeze_loop.body self1 out1 at1)
    (self, out, «at»)

/-- [mldsa::keccak::{mldsa::keccak::Stream}::squeeze]:
    Source: 'common/mldsa/src/keccak.rs' -/
@[reducible]
def _root_.mldsa.keccak.Stream.squeeze
  (self : keccak.Stream) (out : Slice Std.U8) :
  Result (keccak.Stream × (Slice Std.U8))
  := do
  keccak.Stream.squeeze_loop self out 0#usize

/-- [mldsa::keccak::{mldsa::keccak::Xof}::xor]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.xor
  (self : keccak.Xof) («at» : Std.Usize) (byte : Std.U8) :
  Result keccak.Xof
  := do
  let i ← lift (UScalar.cast .U64 byte)
  let i1 ← «at» % 8#usize
  let i2 ← 8#usize * i1
  let i3 ← i <<< i2
  let i4 ← «at» / 8#usize
  let i5 ← Array.index_usize self.state i4
  let i6 ← lift (i5 ^^^ i3)
  let a ← Array.update self.state i4 i6
  ok { self with state := a }

/-- [mldsa::keccak::{mldsa::keccak::Xof}::clear]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.clear (self : keccak.Xof) : Result keccak.Xof := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.state
  ok { self with state := a }

/-- [mldsa::keccak::{mldsa::keccak::Xof}::finish]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.finish (self : keccak.Xof) : Result keccak.Stream := do
  let self1 ← keccak.Xof.xor self self.pos self.suffix
  let i ← self1.rate - 1#usize
  let self2 ← keccak.Xof.xor self1 i 128#u8
  let a ← keccak.keccak_p self2.state self2.rounds
  ok { state := a, rate := self2.rate, rounds := self2.rounds, pos := 0#usize }

/-- [mldsa::keccak::{mldsa::keccak::Stream}::clear]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Stream.clear (self : keccak.Stream) : Result keccak.Stream := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.state
  ok { self with state := a }

/-- [mldsa::keccak::{mldsa::keccak::Xof}::digest64]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.digest64
  (self : keccak.Xof) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let stream ← keccak.Xof.finish self
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [mldsa::keccak::load]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.load (data : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let i ← «at» + 8#usize
  let b ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) data { start := «at», «end» := i }
  let i1 ← Slice.index_usize b 0#usize
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← Slice.index_usize b 1#usize
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← i4 <<< 8#i32
  let i6 ← lift (i2 ||| i5)
  let i7 ← Slice.index_usize b 2#usize
  let i8 ← lift (UScalar.cast .U64 i7)
  let i9 ← i8 <<< 16#i32
  let i10 ← lift (i6 ||| i9)
  let i11 ← Slice.index_usize b 3#usize
  let i12 ← lift (UScalar.cast .U64 i11)
  let i13 ← i12 <<< 24#i32
  let i14 ← lift (i10 ||| i13)
  let i15 ← Slice.index_usize b 4#usize
  let i16 ← lift (UScalar.cast .U64 i15)
  let i17 ← i16 <<< 32#i32
  let i18 ← lift (i14 ||| i17)
  let i19 ← Slice.index_usize b 5#usize
  let i20 ← lift (UScalar.cast .U64 i19)
  let i21 ← i20 <<< 40#i32
  let i22 ← lift (i18 ||| i21)
  let i23 ← Slice.index_usize b 6#usize
  let i24 ← lift (UScalar.cast .U64 i23)
  let i25 ← i24 <<< 48#i32
  let i26 ← lift (i22 ||| i25)
  let i27 ← Slice.index_usize b 7#usize
  let i28 ← lift (UScalar.cast .U64 i27)
  let i29 ← i28 <<< 56#i32
  ok (i26 ||| i29)

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb]: loop body 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.Xof.absorb_loop.body
  (data : Slice Std.U8) (self : keccak.Xof) («at» : Std.Usize) :
  Result (ControlFlow (keccak.Xof × Std.Usize) keccak.Xof)
  := do
  let i := Slice.len data
  if «at» < i
  then
    let i1 ← self.pos % 8#usize
    let (a, i2, i3, i4, i5, at1) ←
      if i1 = 0#usize
      then
        do
        let i6 := Slice.len data
        let i7 ← i6 - «at»
        if i7 >= 8#usize
        then
          let i8 ← keccak.load data «at»
          let i9 ← self.pos / 8#usize
          let i10 ← Array.index_usize self.state i9
          let i11 ← lift (i10 ^^^ i8)
          let a1 ← Array.update self.state i9 i11
          let at2 ← «at» + 8#usize
          let i12 ← self.pos + 8#usize
          ok (a1, self.rate, self.rounds, self.suffix, i12, at2)
        else
          let i8 ← Slice.index_usize data «at»
          let self1 ← keccak.Xof.xor self self.pos i8
          let at2 ← «at» + 1#usize
          let i9 ← self1.pos + 1#usize
          ok (self1.state, self1.rate, self1.rounds, self1.suffix, i9, at2)
      else
        do
        let i6 ← Slice.index_usize data «at»
        let self1 ← keccak.Xof.xor self self.pos i6
        let at2 ← «at» + 1#usize
        let i7 ← self1.pos + 1#usize
        ok (self1.state, self1.rate, self1.rounds, self1.suffix, i7, at2)
    if i5 = i2
    then
      let a1 ← keccak.keccak_p a i3
      ok (cont
        ({ state := a1, rate := i2, rounds := i3, suffix := i4, pos := 0#usize
         }, at1))
    else
      ok (cont
        ({ state := a, rate := i2, rounds := i3, suffix := i4, pos := i5 },
        at1))
  else ok (done self)

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb]: loop 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.Xof.absorb_loop
  (self : keccak.Xof) (data : Slice Std.U8) («at» : Std.Usize) :
  Result keccak.Xof
  := do
  loop
    (fun (self1, at1) => keccak.Xof.absorb_loop.body data self1 at1)
    (self, «at»)

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb]:
    Source: 'common/mldsa/src/keccak.rs' -/
@[reducible]
def _root_.mldsa.keccak.Xof.absorb
  (self : keccak.Xof) (data : Slice Std.U8) : Result keccak.Xof := do
  keccak.Xof.absorb_loop self data 0#usize

/-- [mldsa::keccak::{mldsa::keccak::Xof}::with]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.with
  (self : keccak.Xof) (data : Slice Std.U8) : Result keccak.Xof := do
  keccak.Xof.absorb self data

/-- [mldsa::keccak::{mldsa::keccak::Xof}::new]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.new
  (rate : Std.Usize) (rounds : Std.Usize) (suffix : Std.U8) :
  Result keccak.Xof
  := do
  let a := Array.repeat 25#usize 0#u64
  ok { state := a, rate, rounds, suffix, pos := 0#usize }

/-- [mldsa::keccak::{mldsa::keccak::Xof}::shake256]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.shake256 : Result keccak.Xof := do
  keccak.Xof.new 136#usize 24#usize 31#u8

/-- [mldsa::keccak::{impl core::clone::Clone for mldsa::keccak::Xof}::clone]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.Insts.CoreCloneClone.clone
  (self : keccak.Xof) : Result keccak.Xof := do
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.state
  let i ← lift (core.clone.impls.CloneUsize.clone self.rate)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.rounds)
  let i2 ← lift (core.clone.impls.CloneU8.clone self.suffix)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.pos)
  ok { state := a, rate := i, rounds := i1, suffix := i2, pos := i3 }

/-- Trait implementation: [mldsa::keccak::{impl core::clone::Clone for mldsa::keccak::Xof}]
    Source: 'common/mldsa/src/keccak.rs' -/
@[reducible]
def _root_.mldsa.keccak.Xof.Insts.CoreCloneClone : core.clone.Clone keccak.Xof := {
  clone := keccak.Xof.Insts.CoreCloneClone.clone
}

/-- [mldsa::keccak::{mldsa::keccak::Xof}::shake128]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.shake128 : Result keccak.Xof := do
  keccak.Xof.new 168#usize 24#usize 31#u8

/-- [mldsa::keccak::{mldsa::keccak::Xof}::sha3_224]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.sha3_224 : Result keccak.Xof := do
  keccak.Xof.new 144#usize 24#usize 6#u8

/-- [mldsa::keccak::{mldsa::keccak::Xof}::sha3_256]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.sha3_256 : Result keccak.Xof := do
  keccak.Xof.new 136#usize 24#usize 6#u8

/-- [mldsa::keccak::{mldsa::keccak::Xof}::sha3_384]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.sha3_384 : Result keccak.Xof := do
  keccak.Xof.new 104#usize 24#usize 6#u8

/-- [mldsa::keccak::{mldsa::keccak::Xof}::sha3_512]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.sha3_512 : Result keccak.Xof := do
  keccak.Xof.new 72#usize 24#usize 6#u8

/-- [mldsa::keccak::{mldsa::keccak::Xof}::turbo_shake128]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.turbo_shake128 (domain : Std.U8) : Result keccak.Xof := do
  massert (1#u8 <= domain)
  massert (domain <= 127#u8)
  keccak.Xof.new 168#usize 12#usize domain

/-- [mldsa::keccak::{mldsa::keccak::Xof}::turbo_shake256]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.turbo_shake256 (domain : Std.U8) : Result keccak.Xof := do
  massert (1#u8 <= domain)
  massert (domain <= 127#u8)
  keccak.Xof.new 136#usize 12#usize domain

/-- [mldsa::keccak::{mldsa::keccak::Xof}::fill_block]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.fill_block (self : keccak.Xof) : Result keccak.Xof := do
  if self.pos != 0#usize
  then
    let a ← keccak.keccak_p self.state self.rounds
    ok { self with state := a, pos := 0#usize }
  else ok self

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb_number]: loop body 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.Xof.absorb_number_loop0.body
  (x : Std.U64) (n : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if n < 8#usize
  then
    let i ← 8#usize * n
    let i1 ← x >>> i
    if i1 != 0#u64
    then let n1 ← n + 1#usize
         ok (cont n1)
    else ok (done n)
  else ok (done n)

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb_number]: loop 0:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.Xof.absorb_number_loop0
  (x : Std.U64) (n : Std.Usize) : Result Std.Usize := do
  loop
    (fun n1 => keccak.Xof.absorb_number_loop0.body x n1)
    n

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb_number]: loop body 1:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop_body]
def _root_.mldsa.keccak.Xof.absorb_number_loop1.body
  (x : Std.U64) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    9#usize)) (Array Std.U8 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← n - 1#usize
    let i2 ← i1 - i
    let i3 ← 8#usize * i2
    let i4 ← x >>> i3
    let i5 ← 1#usize + i
    let i6 ← lift (UScalar.cast .U8 i4)
    let a ← Array.update bytes i5 i6
    ok (cont (iter1, a))

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb_number]: loop 1:
    Source: 'common/mldsa/src/keccak.rs' -/
@[rust_loop]
def _root_.mldsa.keccak.Xof.absorb_number_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) (n : Std.Usize)
  (bytes : Array Std.U8 9#usize) :
  Result (Array Std.U8 9#usize)
  := do
  loop
    (fun (iter1, bytes1) => keccak.Xof.absorb_number_loop1.body x n iter1
      bytes1)
    (iter, bytes)

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb_number]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.absorb_number
  (self : keccak.Xof) (x : Std.U64) : Result keccak.Xof := do
  let n ← keccak.Xof.absorb_number_loop0 x 1#usize
  let bytes := Array.repeat 9#usize 0#u8
  let i ← lift (UScalar.cast .U8 n)
  let a ← Array.update bytes 0#usize i
  let bytes1 ←
    keccak.Xof.absorb_number_loop1 { start := 0#usize, «end» := n } x n a
  let i1 ← n + 1#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes1
      { «end» := i1 }
  keccak.Xof.absorb self s

/-- [mldsa::keccak::{mldsa::keccak::Xof}::absorb_string]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.absorb_string
  (self : keccak.Xof) (s : Slice Std.U8) : Result keccak.Xof := do
  let i := Slice.len s
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← 8#u64 * i1
  let self1 ← keccak.Xof.absorb_number self i2
  keccak.Xof.absorb self1 s

/-- [mldsa::keccak::{mldsa::keccak::Xof}::cshake256]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.cshake256
  («name» : Slice Std.U8) (custom : Slice Std.U8) : Result keccak.Xof := do
  let b ← core.slice.Slice.is_empty «name»
  if b
  then
    let b1 ← core.slice.Slice.is_empty custom
    if b1
    then keccak.Xof.shake256
    else
      let x ← keccak.Xof.new 136#usize 24#usize 4#u8
      let s ← lift (Array.to_slice (Array.make 2#usize [ 1#u8, 136#u8 ]))
      let x1 ← keccak.Xof.absorb x s
      let x2 ← keccak.Xof.absorb_string x1 «name»
      let x3 ← keccak.Xof.absorb_string x2 custom
      keccak.Xof.fill_block x3
  else
    let x ← keccak.Xof.new 136#usize 24#usize 4#u8
    let s ← lift (Array.to_slice (Array.make 2#usize [ 1#u8, 136#u8 ]))
    let x1 ← keccak.Xof.absorb x s
    let x2 ← keccak.Xof.absorb_string x1 «name»
    let x3 ← keccak.Xof.absorb_string x2 custom
    keccak.Xof.fill_block x3

/-- [mldsa::keccak::{mldsa::keccak::Xof}::labelled]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.labelled (label : Slice Std.U8) : Result keccak.Xof := do
  let b ← core.slice.Slice.is_empty label
  massert (¬ b)
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  keccak.Xof.cshake256 s label

/-- [mldsa::keccak::{mldsa::keccak::Xof}::kmac256]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.kmac256
  (key : Slice Std.U8) (custom : Slice Std.U8) : Result keccak.Xof := do
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ 75#u8, 77#u8, 65#u8, 67#u8 ]))
  let x ← keccak.Xof.cshake256 s custom
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 1#u8, 136#u8 ]))
  let x1 ← keccak.Xof.absorb x s1
  let x2 ← keccak.Xof.absorb_string x1 key
  keccak.Xof.fill_block x2

/-- [mldsa::keccak::{mldsa::keccak::Xof}::finish_kmac_xof]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.finish_kmac_xof (self : keccak.Xof) : Result keccak.Stream := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, 1#u8 ]))
  let self1 ← keccak.Xof.absorb self s
  keccak.Xof.finish self1

/-- [mldsa::keccak::{mldsa::keccak::Xof}::digest32]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Xof.digest32
  (self : keccak.Xof) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  let stream ← keccak.Xof.finish self
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [mldsa::keccak::{mldsa::keccak::Stream}::byte]:
    Source: 'common/mldsa/src/keccak.rs' -/
def _root_.mldsa.keccak.Stream.byte
  (self : keccak.Stream) : Result (Std.U8 × keccak.Stream) := do
  let (a, i) ←
    if self.pos = self.rate
    then do
         let a1 ← keccak.keccak_p self.state self.rounds
         ok (a1, 0#usize)
    else ok (self.state, self.pos)
  let i1 ← i / 8#usize
  let i2 ← Array.index_usize a i1
  let i3 ← i % 8#usize
  let i4 ← 8#usize * i3
  let i5 ← i2 >>> i4
  let byte ← lift (UScalar.cast .U8 i5)
  let i6 ← i + 1#usize
  ok (byte, { self with state := a, pos := i6 })

end mldsa
