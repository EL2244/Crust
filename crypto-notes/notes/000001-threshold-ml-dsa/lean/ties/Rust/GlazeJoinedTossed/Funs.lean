-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedTossed.Types
import Rust.GlazeJoinedTossed.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined_tossed

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_joined_tossed.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_joined_tossed.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_joined_tossed.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [glaze_joined::form::NARROW_BLOCK]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined_tossed.form.NARROW_BLOCK : form.Params :=
  {
    digest := 48#usize,
    width := 17#usize,
    rows := 49#usize,
    layers := 2#usize,
    points := 5#usize,
    combinations := 5#usize,
    log_leaves := 14#u32,
    positions := 21#usize,
    tests := 17#usize,
    work := (Array.make 2#usize [ 8#u32, 14#u32 ])
  }

/-- [glaze_joined::form::TOSSED_BLOCK]
    Source: 'glaze/joined/src/form.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined_tossed.form.TOSSED_BLOCK : form.Params :=
  {
    form.NARROW_BLOCK
      with
      width := 15#usize,
      rows := 55#usize,
      layers := 4#usize,
      log_leaves := 13#u32,
      positions := 10#usize,
      tests := 9#usize,
      work := (Array.make 2#usize [ 8#u32, 0#u32 ])
  }

/-- [glaze_joined::tossed::SHORT]
    Source: 'glaze/joined/src/tossed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined_tossed.tossed.SHORT : Std.Usize := form.TOSSED_BLOCK.digest

/-- [glaze_joined::tossed::short]:
    Source: 'glaze/joined/src/tossed.rs' -/
def _root_.glaze_joined_tossed.tossed.short
  (label : Slice Std.U8) (context : Slice Std.U8)
  (parts : Array (Slice Std.U8) 2#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let out := Array.repeat 64#usize 0#u8
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s ← Array.index_usize parts 0#usize
  let _ ← Array.index_usize parts 0#usize
  let x2 ← mldsa.keccak.Xof.absorb x1 s
  let s1 ← Array.index_usize parts 1#usize
  let _ ← Array.index_usize parts 1#usize
  let x3 ← mldsa.keccak.Xof.absorb x2 s1
  let s2 ← mldsa.keccak.Xof.finish x3
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := tossed.SHORT }
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (index_mut_back s4)

/-- [glaze_joined::wire::digest]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined_tossed.wire.digest
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let d ← glaze.draw.Draw.new label parts
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← glaze.draw.Draw.fill d s
  ok (to_slice_mut_back s1)

/-- [glaze_joined::tossed::early_commit]:
    Source: 'glaze/joined/src/tossed.rs' -/
def _root_.glaze_joined_tossed.tossed.early_commit
  (sid : Array Std.U8 64#usize) (party : Std.Usize) (secret : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, secret ]))
  wire.digest (Rust.toStr "glaze-tossed/early-commit") s2

/-- [glaze_joined::tossed::early]:
    Source: 'glaze/joined/src/tossed.rs' -/
def _root_.glaze_joined_tossed.tossed.early
  (group : Array Std.U8 64#usize) («name» : Slice Std.U8)
  (digest : Array Std.U8 64#usize) (secrets : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice group)
  let s1 ← lift (Array.to_slice digest)
  let s2 ←
    lift (Array.to_slice (Array.make 4#usize [ s, «name», s1, secrets ]))
  wire.digest (Rust.toStr "glaze-tossed/early") s2

/-- [glaze_joined::tossed::call_secret]:
    Source: 'glaze/joined/src/tossed.rs' -/
def _root_.glaze_joined_tossed.tossed.call_secret
  (context : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 116#u8, 111#u8, 115#u8,
        115#u8, 101#u8, 100#u8, 47#u8, 99#u8, 97#u8, 108#u8, 108#u8, 45#u8,
        115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s1 ← lift (Array.to_slice seed)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let a ← mldsa.keccak.Xof.digest32 x2
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [glaze_joined::tossed::half]:
    Source: 'glaze/joined/src/tossed.rs' -/
def _root_.glaze_joined_tossed.tossed.half
  (context : Slice Std.U8) (block : Array Std.U8 64#usize)
  (leaves : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 116#u8, 111#u8, 115#u8,
        115#u8, 101#u8, 100#u8, 47#u8, 104#u8, 97#u8, 108#u8, 102#u8
        ]))
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := tossed.SHORT }
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) leaves
      { «end» := tossed.SHORT }
  tossed.short s context (Array.make 2#usize [ s1, s2 ])

/-- [glaze_joined::tossed::node]:
    Source: 'glaze/joined/src/tossed.rs' -/
def _root_.glaze_joined_tossed.tossed.node
  (context : Slice Std.U8) (half : Slice Std.U8) (secret : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 116#u8, 111#u8, 115#u8,
        115#u8, 101#u8, 100#u8, 47#u8, 99#u8, 97#u8, 108#u8, 108#u8, 45#u8,
        99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let commitment ← tossed.short s context (Array.make 2#usize [ secret, s1 ])
  let s2 ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 116#u8, 111#u8, 115#u8,
        115#u8, 101#u8, 100#u8, 47#u8, 110#u8, 111#u8, 100#u8, 101#u8
        ]))
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) commitment
      { «end» := tossed.SHORT }
  tossed.short s2 context (Array.make 2#usize [ half, s3 ])

end glaze_joined_tossed
