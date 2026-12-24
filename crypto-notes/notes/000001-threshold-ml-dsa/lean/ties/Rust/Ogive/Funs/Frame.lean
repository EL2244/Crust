-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.RimeSrcParts
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::frame::h]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.h
  (form : params.Form) (tag : Slice Std.U8) : Result frame.Framed := do
  let head ←
    match form with
    | params.Form.Three =>
      ok (Array.to_slice
        (Array.make 12#usize [
          111#u8, 103#u8, 105#u8, 118#u8, 101#u8, 47#u8, 116#u8, 104#u8,
          114#u8, 101#u8, 101#u8, 47#u8
          ]))
    | params.Form.Pairs =>
      ok (Array.to_slice
        (Array.make 12#usize [
          111#u8, 103#u8, 105#u8, 118#u8, 101#u8, 47#u8, 112#u8, 97#u8, 105#u8,
          114#u8, 115#u8, 47#u8
          ]))
    | params.Form.Slots =>
      ok (Array.to_slice
        (Array.make 12#usize [
          111#u8, 103#u8, 105#u8, 118#u8, 101#u8, 47#u8, 115#u8, 108#u8,
          111#u8, 116#u8, 115#u8, 47#u8
          ]))
  frame.Framed.new head tag

/-- [ogive::frame::{ogive::frame::Framed}::word]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.Framed.word
  (self : frame.Framed) (x : Std.U16) : Result frame.Framed := do
  let a ← lift (core.num.U16.to_le_bytes x)
  let s ← lift (Array.to_slice a)
  frame.Framed.part self s

/-- [ogive::frame::{ogive::frame::Framed}::public]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.Framed.public
  (N : Std.Usize) (self : frame.Framed) : Result (Array Std.U8 N) := do
  let out := Array.repeat N 0#u8
  let s ← frame.Framed.open self
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [ogive::frame::{ogive::frame::Framed}::stream]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.Framed.stream
  (self : frame.Framed) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← frame.Framed.open self
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let v1 := deref_mut_back s2
  ok v1

/-- [ogive::frame::{ogive::frame::Framed}::secret]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.Framed.secret
  (N : Std.Usize) (self : frame.Framed) :
  Result (wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← frame.Framed.open self
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a1 := index_mut_back s2
  ok a1

/-- [ogive::frame::f]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.f
  (N : Std.Usize) (key : Array Std.U8 32#usize) (purpose : Std.U8)
  (counter : Std.U32) (label : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat 136#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      1#usize
  let block1 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut block1)
  let s1 ← rime.parts.f key purpose counter label s
  let v1 := deref_mut_back s1
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      136#usize)) v1 0#usize
  let s2 ← lift (Array.to_slice a1)
  wipe.cut N s2 0#usize

/-- [ogive::frame::LINK]
    Source: 'ogive/src/frame.rs' -/
@[global_simps, irreducible] def _root_.ogive.frame.LINK : Std.U8 := 20#u8

/-- [ogive::frame::GATE]
    Source: 'ogive/src/frame.rs' -/
@[global_simps, irreducible] def _root_.ogive.frame.GATE : Std.U8 := 18#u8

/-- [ogive::frame::TAG]
    Source: 'ogive/src/frame.rs' -/
@[global_simps, irreducible] def _root_.ogive.frame.TAG : Std.U8 := 4#u8

/-- [ogive::frame::hk]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.hk (tag : Slice Std.U8) : Result frame.Framed := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  frame.Framed.new s tag

/-- [ogive::frame::ID]
    Source: 'ogive/src/frame.rs' -/
@[global_simps, irreducible] def _root_.ogive.frame.ID : Std.U8 := 1#u8

/-- [ogive::frame::PIECE]
    Source: 'ogive/src/frame.rs' -/
@[global_simps, irreducible] def _root_.ogive.frame.PIECE : Std.U8 := 7#u8

/-- [ogive::frame::POOL]
    Source: 'ogive/src/frame.rs' -/
@[global_simps, irreducible] def _root_.ogive.frame.POOL : Std.U8 := 17#u8

/-- [ogive::frame::SEAL]
    Source: 'ogive/src/frame.rs' -/
@[global_simps, irreducible] def _root_.ogive.frame.SEAL : Std.U8 := 19#u8

/-- [ogive::frame::pair_number]:
    Source: 'ogive/src/frame.rs' -/
def _root_.ogive.frame.pair_number (i : Std.U16) (j : Std.U16) : Result Std.U32 := do
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i2 ← lift (core.convert.num.FromU32U16.from i1)
  let i3 ← i2 <<< 8#i32
  let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 i j
  let i5 ← lift (core.convert.num.FromU32U16.from i4)
  let i6 ← i5 <<< 20#i32
  i3 + i6

end ogive
