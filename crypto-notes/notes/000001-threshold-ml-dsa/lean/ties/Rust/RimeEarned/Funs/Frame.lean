-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedWipe
import Rust.RimeEarned.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::frame::h]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.h (tag : Slice Std.U8) : Result frame.Framed := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 101#u8, 97#u8, 114#u8, 110#u8,
        101#u8, 100#u8, 47#u8
        ]))
  let label ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let label1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 label tag
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U8)
  ok { label := label1, input := w }

/-- [rime_earned::frame::{rime_earned::frame::Framed}::squeeze]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.Framed.squeeze
  (self : frame.Framed) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  let b ← alloc.vec.Vec.is_empty Global self.label
  if b
  then
    let v := self.input
    let s := alloc.vec.Vec.deref v
    capped.hash.shake256 s out
  else
    let s := alloc.vec.Vec.deref self.label
    let v := self.input
    let s1 := alloc.vec.Vec.deref v
    capped.hash.labelled s s1 out

/-- [rime_earned::frame::{rime_earned::frame::Framed}::public]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.Framed.public
  (N : Std.Usize) (self : frame.Framed) : Result (Array Std.U8 N) := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ← frame.Framed.squeeze self s
  ok (to_slice_mut_back s1)

/-- [rime_earned::frame::{rime_earned::frame::Framed}::part]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.Framed.part
  (self : frame.Framed) (x : Slice Std.U8) : Result frame.Framed := do
  let v := self.input
  let i := alloc.vec.Vec.len v
  let i1 ← i + 8#usize
  let i2 := Slice.len x
  let i3 ← i1 + i2
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i3
  let grown ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s := alloc.vec.Vec.deref v
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 grown s
  let i4 := Slice.len x
  let i5 ← lift (UScalar.cast .U64 i4)
  let a ← lift (core.num.U64.to_le_bytes i5)
  let s1 ← lift (Array.to_slice a)
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s1
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 x
  ok { self with input := v4 }

/-- [rime_earned::frame::{rime_earned::frame::Framed}::stream]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.Framed.stream
  (self : frame.Framed) (len : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 ← frame.Framed.squeeze self s
  let v1 := deref_mut_back s1
  ok v1

/-- [rime_earned::frame::ID]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.ID : Std.U8 := 1#u8

/-- [rime_earned::frame::PIECE]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.PIECE : Std.U8 := 7#u8

/-- [rime_earned::frame::TOKEN]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.TOKEN : Std.U8 := 15#u8

/-- [rime_earned::frame::CHECK]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.CHECK : Std.U8 := 16#u8

/-- [rime_earned::frame::TAGS]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.TAGS : Std.U8 := 17#u8

/-- [rime_earned::frame::MASKS]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.MASKS : Std.U8 := 18#u8

/-- [rime_earned::frame::AGAIN]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.AGAIN : Std.U8 := 19#u8

/-- [rime_earned::frame::FIRST]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.FIRST : Std.U8 := 1#u8

/-- [rime_earned::frame::COARSE]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.COARSE : Std.U8 := 2#u8

/-- [rime_earned::frame::FINE]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.FINE : Std.U8 := 3#u8

/-- [rime_earned::frame::COIN]
    Source: 'rime-earned/src/frame.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.frame.COIN : Std.U8 := 4#u8

/-- [rime_earned::frame::{rime_earned::frame::Framed}::headed]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.Framed.headed
  (form : Slice Std.U8) (tag : Slice Std.U8) : Result frame.Framed := do
  let head ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let i := Slice.len form
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) head { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s form
  let head1 := index_mut_back s1
  let i1 := Slice.len form
  let i2 := Slice.len form
  let i3 := Slice.len tag
  let i4 ← i2 + i3
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      head1 { start := i1, «end» := i4 }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 tag
  let head2 := index_mut_back1 s3
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) head2
  ok { label := (alloc.vec.Vec.new Std.U8), input := w }

/-- [rime_earned::frame::{rime_earned::frame::Framed}::word]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.Framed.word
  (self : frame.Framed) (x : Std.U16) : Result frame.Framed := do
  let a ← lift (core.num.U16.to_le_bytes x)
  let s ← lift (Array.to_slice a)
  frame.Framed.part self s

/-- [rime_earned::frame::{rime_earned::frame::Framed}::secret]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.Framed.secret
  (N : Std.Usize) (self : frame.Framed) :
  Result (capped.wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let s1 ← frame.Framed.squeeze self s
  let a1 := index_mut_back s1
  ok a1

/-- [rime_earned::frame::hk]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.hk (tag : Slice Std.U8) : Result frame.Framed := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  frame.Framed.headed s tag

/-- [rime_earned::frame::hr]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.hr
  (set : mldsa.params.Set) (tag : Slice Std.U8) : Result frame.Framed := do
  let b ←
    mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq set mldsa.params.Set.MlDsa65
  let s ←
    if b
    then
      ok (Array.to_slice
        (Array.make 15#usize [
          114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 101#u8, 97#u8, 114#u8, 110#u8,
          101#u8, 100#u8, 45#u8, 54#u8, 53#u8, 47#u8
          ]))
    else
      ok (Array.to_slice
        (Array.make 15#usize [
          114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 101#u8, 97#u8, 114#u8, 110#u8,
          101#u8, 100#u8, 45#u8, 56#u8, 55#u8, 47#u8
          ]))
  frame.Framed.headed s tag

/-- [rime_earned::frame::bytes]:
    Source: 'rime-earned/src/frame.rs' -/
def _root_.rime_earned.frame.bytes
  (tk : Array Std.U8 64#usize) (purpose : Std.U8) (j : Std.U16)
  (draw : Std.U16) (row : Std.U8) (len : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 114#u8, 97#u8, 119#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice tk)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ purpose ]))
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 j
  let f4 ← frame.Framed.word f3 draw
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ row ]))
  let f5 ← frame.Framed.part f4 s3
  frame.Framed.stream f5 len

end rime_earned
