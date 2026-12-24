-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.ZeroizeSrcLib
import Rust.Std.Extra.StrLen
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::lanes::LANES]
    Source: 'seed-engine/src/lanes.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.lanes.LANES : Std.Usize := 4#usize

/-- [seed_engine::lanes::WORDS]
    Source: 'seed-engine/src/lanes.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.lanes.WORDS : Std.Usize := 17#usize

/-- [seed_engine::lanes::KEY_HEAD]
    Source: 'seed-engine/src/lanes.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.lanes.KEY_HEAD : Array Std.U8 5#usize :=
  Array.make 5#usize [ 1#u8, 136#u8, 2#u8, 1#u8, 0#u8 ]

/-- [seed_engine::lanes::INPUT_TAIL]
    Source: 'seed-engine/src/lanes.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.lanes.INPUT_TAIL : Array Std.U8 4#usize :=
  Array.make 4#usize [ 0#u8, 1#u8, 4#u8, 128#u8 ]

/-- [seed_engine::lanes::word]:
    Source: 'seed-engine/src/lanes.rs' -/
def _root_.seed_engine.lanes.word (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let w := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let i ← 8#usize * «at»
  let i1 ← 8#usize * «at»
  let i2 ← i1 + 8#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := i, «end» := i2 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let w1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes w1)

/-- [seed_engine::lanes::prefix]: loop body 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lanes.prefix_loop.body
  (block : Array Std.U8 136#usize) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let s ← lift (Array.to_slice block)
    let i1 ← lanes.word s i
    let a ← Array.update state i i1
    ok (cont (iter1, a))

/-- [seed_engine::lanes::prefix]: loop 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop]
def _root_.seed_engine.lanes.prefix_loop
  (iter : core.ops.range.Range Std.Usize) (block : Array Std.U8 136#usize)
  (state : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => lanes.prefix_loop.body block iter1 state1)
    (iter, state)

/-- [seed_engine::lanes::prefix]:
    Source: 'seed-engine/src/lanes.rs' -/
def _root_.seed_engine.lanes.prefix
  (name1 : Str) (label : Str) : Result (Array Std.U64 25#usize) := do
  let block := Array.repeat 136#usize 0#u8
  let state := Array.repeat 25#usize 0#u64
  let n ← core.str.Str.len name1
  massert (n < 32#usize)
  let i ← core.str.Str.len label
  massert (i < 32#usize)
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := 4#usize }
  let i1 ← lift (UScalar.cast .U8 n)
  let i2 ← 8#u8 * i1
  let s1 ←
    lift (Array.to_slice (Array.make 4#usize [ 1#u8, 136#u8, 1#u8, i2 ]))
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let block1 := index_mut_back s2
  let i3 ← 4#usize + n
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block1
      { start := 4#usize, «end» := i3 }
  let s4 ← core.str.Str.as_bytes name1
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let block2 := index_mut_back1 s5
  let i4 ← 4#usize + n
  let i5 ← 6#usize + n
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block2
      { start := i4, «end» := i5 }
  let i6 ← core.str.Str.len label
  let i7 ← lift (UScalar.cast .U8 i6)
  let i8 ← 8#u8 * i7
  let s7 ← lift (Array.to_slice (Array.make 2#usize [ 1#u8, i8 ]))
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let block3 := index_mut_back2 s8
  let i9 ← 6#usize + n
  let i10 ← 6#usize + n
  let i11 ← core.str.Str.len label
  let i12 ← i10 + i11
  let (s9, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block3
      { start := i9, «end» := i12 }
  let s10 ← core.str.Str.as_bytes label
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let block4 := index_mut_back3 s11
  let state1 ←
    lanes.prefix_loop { start := 0#usize, «end» := lanes.WORDS } block4 state
  mldsa.keccak.keccak_p state1 24#usize

/-- [seed_engine::lanes::{impl core::ops::drop::Drop for seed_engine::lanes::States}::drop]:
    Source: 'seed-engine/src/lanes.rs' -/
def _root_.seed_engine.lanes.States.Insts.CoreOpsDropDrop.drop
  (self : lanes.States) : Result lanes.States := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.words
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.between
  ok { words := a, between := a1 }

/-- Trait implementation: [seed_engine::lanes::{impl core::ops::drop::Drop for seed_engine::lanes::States}]
    Source: 'seed-engine/src/lanes.rs' -/
@[reducible]
def _root_.seed_engine.lanes.States.Insts.CoreOpsDropDrop : core.ops.drop.Drop lanes.States := {
  drop := lanes.States.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::lanes::{seed_engine::lanes::States}::new]:
    Source: 'seed-engine/src/lanes.rs' -/
def _root_.seed_engine.lanes.States.new : Result lanes.States := do
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 25#usize a
  let a2 := Array.repeat 4#usize 0#u64
  let a3 := Array.repeat 25#usize a2
  ok { words := a1, between := a3 }

/-- [seed_engine::lanes::{seed_engine::lanes::States}::start]: loop body 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lanes.States.start_loop.body
  (state : Array Std.U64 25#usize) (iter : core.ops.range.Range Std.Usize)
  (self : lanes.States) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States)
    lanes.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize state i
    let a := Array.repeat 4#usize i1
    let a1 ← Array.update self.words i a
    ok (cont (iter1, { self with words := a1 }))

/-- [seed_engine::lanes::{seed_engine::lanes::States}::start]: loop 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop]
def _root_.seed_engine.lanes.States.start_loop
  (iter : core.ops.range.Range Std.Usize) (self : lanes.States)
  (state : Array Std.U64 25#usize) :
  Result lanes.States
  := do
  loop
    (fun (iter1, self1) => lanes.States.start_loop.body state iter1 self1)
    (iter, self)

/-- [seed_engine::lanes::{seed_engine::lanes::States}::start]:
    Source: 'seed-engine/src/lanes.rs' -/
@[reducible]
def _root_.seed_engine.lanes.States.start
  (self : lanes.States) (state : Array Std.U64 25#usize) :
  Result lanes.States
  := do
  lanes.States.start_loop { start := 0#usize, «end» := 25#usize } self state

/-- [seed_engine::lanes::{seed_engine::lanes::States}::absorb]: loop body 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lanes.States.absorb_loop.body
  (lane : Std.Usize) (block : Array Std.U8 136#usize)
  (iter : core.ops.range.Range Std.Usize) (self : lanes.States) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States)
    lanes.States)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s ← lift (Array.to_slice block)
    let i1 ← lanes.word s i
    let a ← Array.index_usize self.words i
    let i2 ← Array.index_usize a lane
    let i3 ← lift (i2 ^^^ i1)
    let (a1, index_mut_back) ← Array.index_mut_usize self.words i
    let a2 ← Array.update a1 lane i3
    let a3 := index_mut_back a2
    ok (cont (iter1, { self with words := a3 }))

/-- [seed_engine::lanes::{seed_engine::lanes::States}::absorb]: loop 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop]
def _root_.seed_engine.lanes.States.absorb_loop
  (iter : core.ops.range.Range Std.Usize) (self : lanes.States)
  (lane : Std.Usize) (block : Array Std.U8 136#usize) :
  Result lanes.States
  := do
  loop
    (fun (iter1, self1) => lanes.States.absorb_loop.body lane block iter1
      self1)
    (iter, self)

/-- [seed_engine::lanes::{seed_engine::lanes::States}::absorb]:
    Source: 'seed-engine/src/lanes.rs' -/
@[reducible]
def _root_.seed_engine.lanes.States.absorb
  (self : lanes.States) (lane : Std.Usize) (block : Array Std.U8 136#usize) :
  Result lanes.States
  := do
  lanes.States.absorb_loop { start := 0#usize, «end» := lanes.WORDS } self lane
    block

/-- [seed_engine::lanes::round]: loop body 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lanes.round_loop.body
  (a : Array (Array Std.U64 4#usize) 25#usize) (rc : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (o : Array (Array Std.U64 4#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 25#usize)) (Array (Array Std.U64 4#usize) 25#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some l =>
    let a1 ← Array.index_usize a 0#usize
    let i ← Array.index_usize a1 l
    let a2 ← Array.index_usize a 5#usize
    let i1 ← Array.index_usize a2 l
    let i2 ← lift (i ^^^ i1)
    let a3 ← Array.index_usize a 10#usize
    let i3 ← Array.index_usize a3 l
    let i4 ← lift (i2 ^^^ i3)
    let a4 ← Array.index_usize a 15#usize
    let i5 ← Array.index_usize a4 l
    let i6 ← lift (i4 ^^^ i5)
    let a5 ← Array.index_usize a 20#usize
    let i7 ← Array.index_usize a5 l
    let c0 ← lift (i6 ^^^ i7)
    let a6 ← Array.index_usize a 1#usize
    let i8 ← Array.index_usize a6 l
    let a7 ← Array.index_usize a 6#usize
    let i9 ← Array.index_usize a7 l
    let i10 ← lift (i8 ^^^ i9)
    let a8 ← Array.index_usize a 11#usize
    let i11 ← Array.index_usize a8 l
    let i12 ← lift (i10 ^^^ i11)
    let a9 ← Array.index_usize a 16#usize
    let i13 ← Array.index_usize a9 l
    let i14 ← lift (i12 ^^^ i13)
    let a10 ← Array.index_usize a 21#usize
    let i15 ← Array.index_usize a10 l
    let c1 ← lift (i14 ^^^ i15)
    let a11 ← Array.index_usize a 2#usize
    let i16 ← Array.index_usize a11 l
    let a12 ← Array.index_usize a 7#usize
    let i17 ← Array.index_usize a12 l
    let i18 ← lift (i16 ^^^ i17)
    let a13 ← Array.index_usize a 12#usize
    let i19 ← Array.index_usize a13 l
    let i20 ← lift (i18 ^^^ i19)
    let a14 ← Array.index_usize a 17#usize
    let i21 ← Array.index_usize a14 l
    let i22 ← lift (i20 ^^^ i21)
    let a15 ← Array.index_usize a 22#usize
    let i23 ← Array.index_usize a15 l
    let c2 ← lift (i22 ^^^ i23)
    let a16 ← Array.index_usize a 3#usize
    let i24 ← Array.index_usize a16 l
    let a17 ← Array.index_usize a 8#usize
    let i25 ← Array.index_usize a17 l
    let i26 ← lift (i24 ^^^ i25)
    let a18 ← Array.index_usize a 13#usize
    let i27 ← Array.index_usize a18 l
    let i28 ← lift (i26 ^^^ i27)
    let a19 ← Array.index_usize a 18#usize
    let i29 ← Array.index_usize a19 l
    let i30 ← lift (i28 ^^^ i29)
    let a20 ← Array.index_usize a 23#usize
    let i31 ← Array.index_usize a20 l
    let c3 ← lift (i30 ^^^ i31)
    let a21 ← Array.index_usize a 4#usize
    let i32 ← Array.index_usize a21 l
    let a22 ← Array.index_usize a 9#usize
    let i33 ← Array.index_usize a22 l
    let i34 ← lift (i32 ^^^ i33)
    let a23 ← Array.index_usize a 14#usize
    let i35 ← Array.index_usize a23 l
    let i36 ← lift (i34 ^^^ i35)
    let a24 ← Array.index_usize a 19#usize
    let i37 ← Array.index_usize a24 l
    let i38 ← lift (i36 ^^^ i37)
    let a25 ← Array.index_usize a 24#usize
    let i39 ← Array.index_usize a25 l
    let c4 ← lift (i38 ^^^ i39)
    let i40 ← lift (core.num.U64.rotate_left c1 1#u32)
    let d0 ← lift (c4 ^^^ i40)
    let i41 ← lift (core.num.U64.rotate_left c2 1#u32)
    let d1 ← lift (c0 ^^^ i41)
    let i42 ← lift (core.num.U64.rotate_left c3 1#u32)
    let d2 ← lift (c1 ^^^ i42)
    let i43 ← lift (core.num.U64.rotate_left c4 1#u32)
    let d3 ← lift (c2 ^^^ i43)
    let i44 ← lift (core.num.U64.rotate_left c0 1#u32)
    let d4 ← lift (c3 ^^^ i44)
    let a26 ← Array.index_usize a 0#usize
    let i45 ← Array.index_usize a26 l
    let b0 ← lift (i45 ^^^ d0)
    let a27 ← Array.index_usize a 6#usize
    let i46 ← Array.index_usize a27 l
    let i47 ← lift (i46 ^^^ d1)
    let b1 ← lift (core.num.U64.rotate_left i47 44#u32)
    let a28 ← Array.index_usize a 12#usize
    let i48 ← Array.index_usize a28 l
    let i49 ← lift (i48 ^^^ d2)
    let b2 ← lift (core.num.U64.rotate_left i49 43#u32)
    let a29 ← Array.index_usize a 18#usize
    let i50 ← Array.index_usize a29 l
    let i51 ← lift (i50 ^^^ d3)
    let b3 ← lift (core.num.U64.rotate_left i51 21#u32)
    let a30 ← Array.index_usize a 24#usize
    let i52 ← Array.index_usize a30 l
    let i53 ← lift (i52 ^^^ d4)
    let b4 ← lift (core.num.U64.rotate_left i53 14#u32)
    let i54 ← lift (~~~ b1)
    let i55 ← lift (i54 &&& b2)
    let i56 ← lift (b0 ^^^ i55)
    let (a31, index_mut_back) ← Array.index_mut_usize o 0#usize
    let i57 ← lift (i56 ^^^ rc)
    let a32 ← Array.update a31 l i57
    let i58 ← lift (~~~ b2)
    let i59 ← lift (i58 &&& b3)
    let o2 := index_mut_back a32
    let (a33, index_mut_back1) ← Array.index_mut_usize o2 1#usize
    let i60 ← lift (b1 ^^^ i59)
    let a34 ← Array.update a33 l i60
    let i61 ← lift (~~~ b3)
    let i62 ← lift (i61 &&& b4)
    let o3 := index_mut_back1 a34
    let (a35, index_mut_back2) ← Array.index_mut_usize o3 2#usize
    let i63 ← lift (b2 ^^^ i62)
    let a36 ← Array.update a35 l i63
    let i64 ← lift (~~~ b4)
    let i65 ← lift (i64 &&& b0)
    let o4 := index_mut_back2 a36
    let (a37, index_mut_back3) ← Array.index_mut_usize o4 3#usize
    let i66 ← lift (b3 ^^^ i65)
    let a38 ← Array.update a37 l i66
    let i67 ← lift (~~~ b0)
    let i68 ← lift (i67 &&& b1)
    let o5 := index_mut_back3 a38
    let (a39, index_mut_back4) ← Array.index_mut_usize o5 4#usize
    let i69 ← lift (b4 ^^^ i68)
    let a40 ← Array.update a39 l i69
    let a41 ← Array.index_usize a 3#usize
    let i70 ← Array.index_usize a41 l
    let i71 ← lift (i70 ^^^ d3)
    let b01 ← lift (core.num.U64.rotate_left i71 28#u32)
    let a42 ← Array.index_usize a 9#usize
    let i72 ← Array.index_usize a42 l
    let i73 ← lift (i72 ^^^ d4)
    let b11 ← lift (core.num.U64.rotate_left i73 20#u32)
    let a43 ← Array.index_usize a 10#usize
    let i74 ← Array.index_usize a43 l
    let i75 ← lift (i74 ^^^ d0)
    let b21 ← lift (core.num.U64.rotate_left i75 3#u32)
    let a44 ← Array.index_usize a 16#usize
    let i76 ← Array.index_usize a44 l
    let i77 ← lift (i76 ^^^ d1)
    let b31 ← lift (core.num.U64.rotate_left i77 45#u32)
    let a45 ← Array.index_usize a 22#usize
    let i78 ← Array.index_usize a45 l
    let i79 ← lift (i78 ^^^ d2)
    let b41 ← lift (core.num.U64.rotate_left i79 61#u32)
    let i80 ← lift (~~~ b11)
    let i81 ← lift (i80 &&& b21)
    let o6 := index_mut_back4 a40
    let (a46, index_mut_back5) ← Array.index_mut_usize o6 5#usize
    let i82 ← lift (b01 ^^^ i81)
    let a47 ← Array.update a46 l i82
    let i83 ← lift (~~~ b21)
    let i84 ← lift (i83 &&& b31)
    let o7 := index_mut_back5 a47
    let (a48, index_mut_back6) ← Array.index_mut_usize o7 6#usize
    let i85 ← lift (b11 ^^^ i84)
    let a49 ← Array.update a48 l i85
    let i86 ← lift (~~~ b31)
    let i87 ← lift (i86 &&& b41)
    let o8 := index_mut_back6 a49
    let (a50, index_mut_back7) ← Array.index_mut_usize o8 7#usize
    let i88 ← lift (b21 ^^^ i87)
    let a51 ← Array.update a50 l i88
    let i89 ← lift (~~~ b41)
    let i90 ← lift (i89 &&& b01)
    let o9 := index_mut_back7 a51
    let (a52, index_mut_back8) ← Array.index_mut_usize o9 8#usize
    let i91 ← lift (b31 ^^^ i90)
    let a53 ← Array.update a52 l i91
    let i92 ← lift (~~~ b01)
    let i93 ← lift (i92 &&& b11)
    let o10 := index_mut_back8 a53
    let (a54, index_mut_back9) ← Array.index_mut_usize o10 9#usize
    let i94 ← lift (b41 ^^^ i93)
    let a55 ← Array.update a54 l i94
    let a56 ← Array.index_usize a 1#usize
    let i95 ← Array.index_usize a56 l
    let i96 ← lift (i95 ^^^ d1)
    let b02 ← lift (core.num.U64.rotate_left i96 1#u32)
    let a57 ← Array.index_usize a 7#usize
    let i97 ← Array.index_usize a57 l
    let i98 ← lift (i97 ^^^ d2)
    let b12 ← lift (core.num.U64.rotate_left i98 6#u32)
    let a58 ← Array.index_usize a 13#usize
    let i99 ← Array.index_usize a58 l
    let i100 ← lift (i99 ^^^ d3)
    let b22 ← lift (core.num.U64.rotate_left i100 25#u32)
    let a59 ← Array.index_usize a 19#usize
    let i101 ← Array.index_usize a59 l
    let i102 ← lift (i101 ^^^ d4)
    let b32 ← lift (core.num.U64.rotate_left i102 8#u32)
    let a60 ← Array.index_usize a 20#usize
    let i103 ← Array.index_usize a60 l
    let i104 ← lift (i103 ^^^ d0)
    let b42 ← lift (core.num.U64.rotate_left i104 18#u32)
    let i105 ← lift (~~~ b12)
    let i106 ← lift (i105 &&& b22)
    let o11 := index_mut_back9 a55
    let (a61, index_mut_back10) ← Array.index_mut_usize o11 10#usize
    let i107 ← lift (b02 ^^^ i106)
    let a62 ← Array.update a61 l i107
    let i108 ← lift (~~~ b22)
    let i109 ← lift (i108 &&& b32)
    let o12 := index_mut_back10 a62
    let (a63, index_mut_back11) ← Array.index_mut_usize o12 11#usize
    let i110 ← lift (b12 ^^^ i109)
    let a64 ← Array.update a63 l i110
    let i111 ← lift (~~~ b32)
    let i112 ← lift (i111 &&& b42)
    let o13 := index_mut_back11 a64
    let (a65, index_mut_back12) ← Array.index_mut_usize o13 12#usize
    let i113 ← lift (b22 ^^^ i112)
    let a66 ← Array.update a65 l i113
    let i114 ← lift (~~~ b42)
    let i115 ← lift (i114 &&& b02)
    let o14 := index_mut_back12 a66
    let (a67, index_mut_back13) ← Array.index_mut_usize o14 13#usize
    let i116 ← lift (b32 ^^^ i115)
    let a68 ← Array.update a67 l i116
    let i117 ← lift (~~~ b02)
    let i118 ← lift (i117 &&& b12)
    let o15 := index_mut_back13 a68
    let (a69, index_mut_back14) ← Array.index_mut_usize o15 14#usize
    let i119 ← lift (b42 ^^^ i118)
    let a70 ← Array.update a69 l i119
    let a71 ← Array.index_usize a 4#usize
    let i120 ← Array.index_usize a71 l
    let i121 ← lift (i120 ^^^ d4)
    let b03 ← lift (core.num.U64.rotate_left i121 27#u32)
    let a72 ← Array.index_usize a 5#usize
    let i122 ← Array.index_usize a72 l
    let i123 ← lift (i122 ^^^ d0)
    let b13 ← lift (core.num.U64.rotate_left i123 36#u32)
    let a73 ← Array.index_usize a 11#usize
    let i124 ← Array.index_usize a73 l
    let i125 ← lift (i124 ^^^ d1)
    let b23 ← lift (core.num.U64.rotate_left i125 10#u32)
    let a74 ← Array.index_usize a 17#usize
    let i126 ← Array.index_usize a74 l
    let i127 ← lift (i126 ^^^ d2)
    let b33 ← lift (core.num.U64.rotate_left i127 15#u32)
    let a75 ← Array.index_usize a 23#usize
    let i128 ← Array.index_usize a75 l
    let i129 ← lift (i128 ^^^ d3)
    let b43 ← lift (core.num.U64.rotate_left i129 56#u32)
    let i130 ← lift (~~~ b13)
    let i131 ← lift (i130 &&& b23)
    let o16 := index_mut_back14 a70
    let (a76, index_mut_back15) ← Array.index_mut_usize o16 15#usize
    let i132 ← lift (b03 ^^^ i131)
    let a77 ← Array.update a76 l i132
    let i133 ← lift (~~~ b23)
    let i134 ← lift (i133 &&& b33)
    let o17 := index_mut_back15 a77
    let (a78, index_mut_back16) ← Array.index_mut_usize o17 16#usize
    let i135 ← lift (b13 ^^^ i134)
    let a79 ← Array.update a78 l i135
    let i136 ← lift (~~~ b33)
    let i137 ← lift (i136 &&& b43)
    let o18 := index_mut_back16 a79
    let (a80, index_mut_back17) ← Array.index_mut_usize o18 17#usize
    let i138 ← lift (b23 ^^^ i137)
    let a81 ← Array.update a80 l i138
    let i139 ← lift (~~~ b43)
    let i140 ← lift (i139 &&& b03)
    let o19 := index_mut_back17 a81
    let (a82, index_mut_back18) ← Array.index_mut_usize o19 18#usize
    let i141 ← lift (b33 ^^^ i140)
    let a83 ← Array.update a82 l i141
    let i142 ← lift (~~~ b03)
    let i143 ← lift (i142 &&& b13)
    let o20 := index_mut_back18 a83
    let (a84, index_mut_back19) ← Array.index_mut_usize o20 19#usize
    let i144 ← lift (b43 ^^^ i143)
    let a85 ← Array.update a84 l i144
    let a86 ← Array.index_usize a 2#usize
    let i145 ← Array.index_usize a86 l
    let i146 ← lift (i145 ^^^ d2)
    let b04 ← lift (core.num.U64.rotate_left i146 62#u32)
    let a87 ← Array.index_usize a 8#usize
    let i147 ← Array.index_usize a87 l
    let i148 ← lift (i147 ^^^ d3)
    let b14 ← lift (core.num.U64.rotate_left i148 55#u32)
    let a88 ← Array.index_usize a 14#usize
    let i149 ← Array.index_usize a88 l
    let i150 ← lift (i149 ^^^ d4)
    let b24 ← lift (core.num.U64.rotate_left i150 39#u32)
    let a89 ← Array.index_usize a 15#usize
    let i151 ← Array.index_usize a89 l
    let i152 ← lift (i151 ^^^ d0)
    let b34 ← lift (core.num.U64.rotate_left i152 41#u32)
    let a90 ← Array.index_usize a 21#usize
    let i153 ← Array.index_usize a90 l
    let i154 ← lift (i153 ^^^ d1)
    let b44 ← lift (core.num.U64.rotate_left i154 2#u32)
    let i155 ← lift (~~~ b14)
    let i156 ← lift (i155 &&& b24)
    let o21 := index_mut_back19 a85
    let (a91, index_mut_back20) ← Array.index_mut_usize o21 20#usize
    let i157 ← lift (b04 ^^^ i156)
    let a92 ← Array.update a91 l i157
    let i158 ← lift (~~~ b24)
    let i159 ← lift (i158 &&& b34)
    let o22 := index_mut_back20 a92
    let (a93, index_mut_back21) ← Array.index_mut_usize o22 21#usize
    let i160 ← lift (b14 ^^^ i159)
    let a94 ← Array.update a93 l i160
    let i161 ← lift (~~~ b34)
    let i162 ← lift (i161 &&& b44)
    let o23 := index_mut_back21 a94
    let (a95, index_mut_back22) ← Array.index_mut_usize o23 22#usize
    let i163 ← lift (b24 ^^^ i162)
    let a96 ← Array.update a95 l i163
    let i164 ← lift (~~~ b44)
    let i165 ← lift (i164 &&& b04)
    let o24 := index_mut_back22 a96
    let (a97, index_mut_back23) ← Array.index_mut_usize o24 23#usize
    let i166 ← lift (b34 ^^^ i165)
    let a98 ← Array.update a97 l i166
    let i167 ← lift (~~~ b04)
    let i168 ← lift (i167 &&& b14)
    let o25 := index_mut_back23 a98
    let (a99, index_mut_back24) ← Array.index_mut_usize o25 24#usize
    let i169 ← lift (b44 ^^^ i168)
    let a100 ← Array.update a99 l i169
    let a101 := index_mut_back24 a100
    ok (cont (iter1, a101))

/-- [seed_engine::lanes::round]: loop 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop]
def _root_.seed_engine.lanes.round_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 25#usize)
  (o : Array (Array Std.U64 4#usize) 25#usize) (rc : Std.U64) :
  Result (Array (Array Std.U64 4#usize) 25#usize)
  := do
  loop
    (fun (iter1, o1) => lanes.round_loop.body a rc iter1 o1)
    (iter, o)

/-- [seed_engine::lanes::round]:
    Source: 'seed-engine/src/lanes.rs' -/
@[reducible]
def _root_.seed_engine.lanes.round
  (a : Array (Array Std.U64 4#usize) 25#usize)
  (o : Array (Array Std.U64 4#usize) 25#usize) (rc : Std.U64) :
  Result (Array (Array Std.U64 4#usize) 25#usize)
  := do
  lanes.round_loop { start := 0#usize, «end» := lanes.LANES } a o rc

/-- [seed_engine::lanes::RC]
    Source: 'seed-engine/src/lanes.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.lanes.RC : Array Std.U64 24#usize :=
  Array.make 24#usize [
    1#u64, 32898#u64, 9223372036854808714#u64, 9223372039002292224#u64,
    32907#u64, 2147483649#u64, 9223372039002292353#u64,
    9223372036854808585#u64, 138#u64, 136#u64, 2147516425#u64, 2147483658#u64,
    2147516555#u64, 9223372036854775947#u64, 9223372036854808713#u64,
    9223372036854808579#u64, 9223372036854808578#u64, 9223372036854775936#u64,
    32778#u64, 9223372039002259466#u64, 9223372039002292353#u64,
    9223372036854808704#u64, 2147483649#u64, 9223372039002292232#u64
    ]

/-- [seed_engine::lanes::permute]: loop body 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lanes.permute_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (state : Array (Array Std.U64 4#usize) 25#usize)
  (between : Array (Array Std.U64 4#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 25#usize) × (Array (Array Std.U64 4#usize) 25#usize)) ((Array
    (Array Std.U64 4#usize) 25#usize) × (Array (Array Std.U64 4#usize)
    25#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (state, between))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize lanes.RC i1
    let between1 ← lanes.round state between i2
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize lanes.RC i4
    let state1 ← lanes.round between1 state i5
    ok (cont (iter1, state1, between1))

/-- [seed_engine::lanes::permute]: loop 0:
    Source: 'seed-engine/src/lanes.rs' -/
@[rust_loop]
def _root_.seed_engine.lanes.permute_loop
  (iter : core.ops.range.Range Std.Usize)
  (state : Array (Array Std.U64 4#usize) 25#usize)
  (between : Array (Array Std.U64 4#usize) 25#usize) :
  Result ((Array (Array Std.U64 4#usize) 25#usize) × (Array (Array Std.U64
    4#usize) 25#usize))
  := do
  loop
    (fun (iter1, state1, between1) => lanes.permute_loop.body iter1 state1
      between1)
    (iter, state, between)

/-- [seed_engine::lanes::permute]:
    Source: 'seed-engine/src/lanes.rs' -/
@[reducible]
def _root_.seed_engine.lanes.permute
  (state : Array (Array Std.U64 4#usize) 25#usize)
  (between : Array (Array Std.U64 4#usize) 25#usize) :
  Result ((Array (Array Std.U64 4#usize) 25#usize) × (Array (Array Std.U64
    4#usize) 25#usize))
  := do
  lanes.permute_loop { start := 0#usize, «end» := 12#usize } state between

/-- [seed_engine::lanes::{seed_engine::lanes::States}::permute]:
    Source: 'seed-engine/src/lanes.rs' -/
def _root_.seed_engine.lanes.States.permute (self : lanes.States) : Result lanes.States := do
  let (a, a1) ← lanes.permute self.words self.between
  ok { words := a, between := a1 }

end seed_engine
