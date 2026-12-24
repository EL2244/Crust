-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Input}::public]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.Input.public
  (self : groups.draw.Input) : Result (Array Std.U8 64#usize) := do
  mldsa.keccak.Xof.digest64 self

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Input}::part]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.Input.part
  (self : groups.draw.Input) (x : Slice Std.U8) :
  Result groups.draw.Input
  := do
  let x1 ← mldsa.keccak.Xof.absorb_string self x
  ok x1

/-- [rime_earned::groups::draw::named]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.named
  (family : Slice Std.U8) (label : Slice Std.U8) :
  Result mldsa.keccak.Xof
  := do
  let v ← pack.join family label
  let s := alloc.vec.Vec.deref v
  mldsa.keccak.Xof.labelled s

/-- [rime_earned::groups::draw::hx]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.hx (label : Slice Std.U8) : Result groups.draw.Input := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 103#u8, 114#u8, 111#u8,
        117#u8, 112#u8, 115#u8, 47#u8
        ]))
  let x ← groups.draw.named s label
  ok x

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Draw}::fill]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.Draw.fill
  (self : groups.draw.Draw) (out : Slice Std.U8) :
  Result (groups.draw.Draw × (Slice Std.U8))
  := do
  let (s, out1) ← mldsa.keccak.Stream.squeeze self out
  ok (s, out1)

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Input}::secret]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.Input.secret
  (N : Std.Usize) (self : groups.draw.Input) :
  Result (capped.wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← mldsa.keccak.Xof.finish self
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a1 := index_mut_back s2
  ok a1

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Input}::stream]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.Input.stream
  (self : groups.draw.Input) : Result groups.draw.Draw := do
  let s ← mldsa.keccak.Xof.finish self
  ok s

/-- [rime_earned::groups::draw::hk]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.hk (label : Slice Std.U8) : Result mldsa.keccak.Xof := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8
        ]))
  groups.draw.named s label

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Draw}::word]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.Draw.word
  (self : groups.draw.Draw) : Result (Std.U64 × groups.draw.Draw) := do
  let b := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s1, s2) ← mldsa.keccak.Stream.squeeze self s
  let b1 := to_slice_mut_back s2
  let i ← lift (core.num.U64.from_le_bytes b1)
  ok (i, s1)

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Draw}::below_prime]: loop body 0:
    Source: 'rime-earned/src/groups/draw.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.draw.Draw.below_prime_loop.body
  (n : Std.U64) (m : Std.U128) (self : groups.draw.Draw) (x : Std.U64) :
  Result (ControlFlow (groups.draw.Draw × Std.U64) (groups.draw.Draw ×
    Std.U64))
  := do
  let i ← lift (core.convert.num.FromU128U64.from x)
  let i1 ← lift (core.convert.num.FromU128U64.from n)
  let i2 ← m * i1
  let b ← ct.open core.core.marker.CopyBool (i < i2)
  if b
  then ok (done (self, x))
  else let (x1, self1) ← groups.draw.Draw.word self
       ok (cont (self1, x1))

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Draw}::below_prime]: loop 0:
    Source: 'rime-earned/src/groups/draw.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.draw.Draw.below_prime_loop
  (self : groups.draw.Draw) (n : Std.U64) (m : Std.U128) (x : Std.U64) :
  Result (groups.draw.Draw × Std.U64)
  := do
  loop
    (fun (self1, x1) => groups.draw.Draw.below_prime_loop.body n m self1 x1)
    (self, x)

/-- [rime_earned::groups::draw::{rime_earned::groups::draw::Draw}::below_prime]:
    Source: 'rime-earned/src/groups/draw.rs' -/
def _root_.rime_earned.groups.draw.Draw.below_prime
  (self : groups.draw.Draw) : Result (Std.U32 × groups.draw.Draw) := do
  let i ← prime.PRIME
  let n ← lift (core.convert.num.FromU64U32.from i)
  let i1 ← 1#u128 <<< 64#i32
  let i2 ← prime.PRIME
  let i3 ← lift (core.convert.num.FromU128U32.from i2)
  let m ← i1 / i3
  let (x, self1) ← groups.draw.Draw.word self
  let (self2, x1) ← groups.draw.Draw.below_prime_loop self1 n m x
  let i4 ← lift (core.convert.num.FromU128U64.from x1)
  let i5 ← lift (core.num.U128.wrapping_mul i4 m)
  let i6 ← i5 >>> 64#i32
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← lift (core.num.U64.wrapping_mul i7 n)
  let r ← lift (core.num.U64.wrapping_sub x1 i8)
  let less ← lift (core.num.U64.wrapping_sub r n)
  let i9 ← less >>> 63#i32
  let i10 ← core.hint.black_box i9
  let i11 ← core.num.U64.wrapping_neg i10
  let i12 ← lift (n &&& i11)
  let i13 ← lift (core.num.U64.wrapping_add less i12)
  let i14 ← lift (UScalar.cast .U32 i13)
  ok (i14, self2)

end rime_earned
