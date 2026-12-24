-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::stream::LANES]
    Source: 'glaze/shared/src/stream.rs' -/
@[global_simps, irreducible] def _root_.pingo.stream.LANES : Std.Usize := 4#usize

/-- [pingo::stream::word]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.word (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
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

/-- [pingo::stream::{pingo::stream::Four}::seed]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.seed_loop.body
  (lane : Std.Usize) (seed : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (self : stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four)
    stream.Four)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s ← lift (Array.to_slice seed)
    let i1 ← stream.word s i
    let a ← Array.index_usize self.state i
    let i2 ← Array.index_usize a lane
    let i3 ← lift (i2 ^^^ i1)
    let (a1, index_mut_back) ← Array.index_mut_usize self.state i
    let a2 ← Array.update a1 lane i3
    let a3 := index_mut_back a2
    ok (cont (iter1, { self with state := a3 }))

/-- [pingo::stream::{pingo::stream::Four}::seed]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.seed_loop
  (iter : core.ops.range.Range Std.Usize) (self : stream.Four)
  (lane : Std.Usize) (seed : Array Std.U8 32#usize) :
  Result stream.Four
  := do
  loop
    (fun (iter1, self1) => stream.Four.seed_loop.body lane seed iter1 self1)
    (iter, self)

/-- [pingo::stream::{pingo::stream::Four}::seed]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.seed
  (self : stream.Four) (lane : Std.Usize) (seed : Array Std.U8 32#usize)
  (group : Std.U64) :
  Result stream.Four
  := do
  let self1 ←
    stream.Four.seed_loop { start := 0#usize, «end» := 4#usize } self lane seed
  let a ← Array.index_usize self1.state 4#usize
  let i ← Array.index_usize a lane
  let i1 ← lift (i ^^^ group)
  let (a1, index_mut_back) ← Array.index_mut_usize self1.state 4#usize
  let a2 ← Array.update a1 lane i1
  let a3 := index_mut_back a2
  ok { self1 with state := a3 }

/-- [pingo::stream::{pingo::stream::Four}::start]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.start_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : stream.Four)
  (start : stream.Start) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four ×
    stream.Start) stream.Four)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize start i
    let a := Array.repeat 4#usize i1
    let a1 ← Array.update self.state i a
    ok (cont (iter1, { self with state := a1 }, start))

/-- [pingo::stream::{pingo::stream::Four}::start]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.start_loop
  (iter : core.ops.range.Range Std.Usize) (self : stream.Four)
  (start : stream.Start) :
  Result stream.Four
  := do
  loop
    (fun (iter1, self1, start1) => stream.Four.start_loop.body iter1 self1
      start1)
    (iter, self, start)

/-- [pingo::stream::{pingo::stream::Four}::start]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.start
  (self : stream.Four) (start : stream.Start)
  (seeds1 : Array (Array Std.U8 32#usize) 4#usize)
  (groups : Array Std.U64 4#usize) :
  Result stream.Four
  := do
  let self1 ←
    stream.Four.start_loop { start := 0#usize, «end» := 25#usize } self start
  let a ← Array.index_usize seeds1 0#usize
  let i ← Array.index_usize groups 0#usize
  let self2 ← stream.Four.seed self1 0#usize a i
  let a1 ← Array.index_usize seeds1 1#usize
  let i1 ← Array.index_usize groups 1#usize
  let self3 ← stream.Four.seed self2 1#usize a1 i1
  let a2 ← Array.index_usize seeds1 2#usize
  let i2 ← Array.index_usize groups 2#usize
  let self4 ← stream.Four.seed self3 2#usize a2 i2
  let a3 ← Array.index_usize seeds1 3#usize
  let i3 ← Array.index_usize groups 3#usize
  stream.Four.seed self4 3#usize a3 i3

/-- [pingo::stream::round]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.round_loop.body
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

/-- [pingo::stream::round]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.round_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 25#usize)
  (o : Array (Array Std.U64 4#usize) 25#usize) (rc : Std.U64) :
  Result (Array (Array Std.U64 4#usize) 25#usize)
  := do
  loop
    (fun (iter1, o1) => stream.round_loop.body a rc iter1 o1)
    (iter, o)

/-- [pingo::stream::round]:
    Source: 'glaze/shared/src/stream.rs' -/
@[reducible]
def _root_.pingo.stream.round
  (a : Array (Array Std.U64 4#usize) 25#usize)
  (o : Array (Array Std.U64 4#usize) 25#usize) (rc : Std.U64) :
  Result (Array (Array Std.U64 4#usize) 25#usize)
  := do
  stream.round_loop { start := 0#usize, «end» := stream.LANES } a o rc

/-- [pingo::stream::RC]
    Source: 'glaze/shared/src/stream.rs' -/
@[global_simps, irreducible]
def _root_.pingo.stream.RC : Array Std.U64 24#usize :=
  Array.make 24#usize [
    1#u64, 32898#u64, 9223372036854808714#u64, 9223372039002292224#u64,
    32907#u64, 2147483649#u64, 9223372039002292353#u64,
    9223372036854808585#u64, 138#u64, 136#u64, 2147516425#u64, 2147483658#u64,
    2147516555#u64, 9223372036854775947#u64, 9223372036854808713#u64,
    9223372036854808579#u64, 9223372036854808578#u64, 9223372036854775936#u64,
    32778#u64, 9223372039002259466#u64, 9223372039002292353#u64,
    9223372036854808704#u64, 2147483649#u64, 9223372039002292232#u64
    ]

/-- [pingo::stream::permute]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.permute_loop.body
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
    let i2 ← Array.index_usize stream.RC i1
    let between1 ← stream.round state between i2
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize stream.RC i4
    let state1 ← stream.round between1 state i5
    ok (cont (iter1, state1, between1))

/-- [pingo::stream::permute]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.permute_loop
  (iter : core.ops.range.Range Std.Usize)
  (state : Array (Array Std.U64 4#usize) 25#usize)
  (between : Array (Array Std.U64 4#usize) 25#usize) :
  Result ((Array (Array Std.U64 4#usize) 25#usize) × (Array (Array Std.U64
    4#usize) 25#usize))
  := do
  loop
    (fun (iter1, state1, between1) => stream.permute_loop.body iter1 state1
      between1)
    (iter, state, between)

/-- [pingo::stream::permute]:
    Source: 'glaze/shared/src/stream.rs' -/
@[reducible]
def _root_.pingo.stream.permute
  (state : Array (Array Std.U64 4#usize) 25#usize)
  (between : Array (Array Std.U64 4#usize) 25#usize) :
  Result ((Array (Array Std.U64 4#usize) 25#usize) × (Array (Array Std.U64
    4#usize) 25#usize))
  := do
  stream.permute_loop { start := 0#usize, «end» := 12#usize } state between

/-- [pingo::stream::{pingo::stream::Four}::next]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.next
  (self : stream.Four) :
  Result ((Array (Array Std.U64 4#usize) 17#usize) × stream.Four)
  := do
  let (a, a1) ← stream.permute self.state self.between
  let s ← lift (Array.to_slice a)
  let o ← core.slice.Slice.split_first_chunk 17#usize s
  let (a2, _) ← core.option.Option.unwrap o
  ok (a2, { state := a, between := a1 })

/-- [pingo::stream::{pingo::stream::Four}::block]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.block
  (self : stream.Four) :
  Result ((Slice (Array Std.U64 4#usize)) × stream.Four)
  := do
  let (a, self1) ← stream.Four.next self
  let s ← lift (Array.to_slice a)
  ok (s, self1)

/-- [pingo::stream::{pingo::stream::Four}::idle]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.idle : Result stream.Four := do
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 25#usize a
  let a2 := Array.repeat 4#usize 0#u64
  let a3 := Array.repeat 25#usize a2
  ok { state := a1, between := a3 }

/-- [pingo::stream::{impl core::ops::drop::Drop for pingo::stream::Start}::drop]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Start.Insts.CoreOpsDropDrop.drop
  (self : stream.Start) : Result stream.Start := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- [pingo::stream::INPUT]
    Source: 'glaze/shared/src/stream.rs' -/
@[global_simps, irreducible] def _root_.pingo.stream.INPUT : Std.Usize := 95#usize

/-- [pingo::stream::WORDS]
    Source: 'glaze/shared/src/stream.rs' -/
@[global_simps, irreducible] def _root_.pingo.stream.WORDS : Std.Usize := 17#usize

/-- [pingo::stream::{pingo::stream::Label}::on]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Label.on_loop.body
  (tail : Array Std.U8 96#usize) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let s ← lift (Array.to_slice tail)
    let i1 ← stream.word s i
    let i2 ← 5#usize + i
    let i3 ← Array.index_usize state i2
    let i4 ← lift (i3 ^^^ i1)
    let a ← Array.update state i2 i4
    ok (cont (iter1, a))

/-- [pingo::stream::{pingo::stream::Label}::on]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Label.on_loop
  (iter : core.ops.range.Range Std.Usize) (tail : Array Std.U8 96#usize)
  (state : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => stream.Label.on_loop.body tail iter1 state1)
    (iter, state)

/-- [pingo::stream::{pingo::stream::Label}::on]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Label.on
  (self : stream.Label) (input : Slice Std.U8) : Result stream.Start := do
  let i := Slice.len input
  massert (i <= stream.INPUT)
  let tail := Array.repeat 96#usize 0#u8
  let i1 := Slice.len input
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) tail
      { «end» := i1 }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s input
  let i2 := Slice.len input
  let tail1 := index_mut_back s1
  let tail2 ← Array.update tail1 i2 4#u8
  let i3 ← Array.index_usize tail2 stream.INPUT
  let i4 ← lift (i3 ||| 128#u8)
  let a ← Array.update tail2 stream.INPUT i4
  let i5 ← stream.WORDS - 5#usize
  let state ← stream.Label.on_loop { start := 0#usize, «end» := i5 } a self
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) a
  ok state

/-- [pingo::stream::{impl core::ops::drop::Drop for pingo::stream::Four}::drop]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.Insts.CoreOpsDropDrop.drop
  (self : stream.Four) : Result stream.Four := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.state
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.between
  ok { state := a, between := a1 }

/-- [pingo::stream::{pingo::stream::Label}::new]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Label.new_loop.body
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
    let i1 ← Array.index_usize block i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let i7 ← Array.index_usize state i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update state i6 i8
    ok (cont (iter1, a))

/-- [pingo::stream::{pingo::stream::Label}::new]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Label.new_loop
  (iter : core.ops.range.Range Std.Usize) (block : Array Std.U8 136#usize)
  (state : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => stream.Label.new_loop.body block iter1 state1)
    (iter, state)

/-- [pingo::stream::{pingo::stream::Label}::new]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Label.new (label : Str) : Result stream.Label := do
  let s ← core.str.Str.as_bytes label
  let b ← core.slice.Slice.is_empty s
  massert (¬ b)
  let i := Slice.len s
  massert (i < 32#usize)
  let block := Array.repeat 136#usize 0#u8
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := 6#usize }
  let i1 := Slice.len s
  let i2 ← lift (UScalar.cast .U8 i1)
  let i3 ← 8#u8 * i2
  let s2 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 1#u8, 136#u8, 1#u8, 0#u8, 1#u8, i3 ]))
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  let block1 := index_mut_back s3
  let i4 := Slice.len s
  let i5 ← 6#usize + i4
  let (s4, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block1
      { start := 6#usize, «end» := i5 }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s
  let state := Array.repeat 25#usize 0#u64
  let i6 ← 8#usize * stream.WORDS
  let block2 := index_mut_back1 s5
  let state1 ←
    stream.Label.new_loop { start := 0#usize, «end» := i6 } block2 state
  let state2 ← mldsa.keccak.keccak_p state1 24#usize
  ok state2

/-- [pingo::stream::one]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.one
  (label : Str) (seed : Array Std.U8 32#usize) (group : Std.U64)
  (input : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U64.to_le_bytes group)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 input
  mldsa.keccak.Xof.finish x3

/-- [pingo::stream::{pingo::stream::Four}::new]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.new
  (label : stream.Label) (seeds1 : Array (Array Std.U8 32#usize) 4#usize)
  (groups : Array Std.U64 4#usize) (input : Slice Std.U8) :
  Result stream.Four
  := do
  let out ← stream.Four.idle
  let s ← stream.Label.on label input
  stream.Four.start out s seeds1 groups

/-- [pingo::stream::{pingo::stream::Four}::private]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.private
  (label : Str) (secret : Array Std.U8 64#usize) : Result stream.Four := do
  let a := Array.repeat 32#usize 0#u8
  let seed ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) secret
      { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let l ← stream.Label.new label
  let a2 := to_slice_mut_back s2
  let seed1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed1
  let a4 := Array.repeat 4#usize a3
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) secret
      { start := 32#usize }
  stream.Four.new l a4 (Array.make 4#usize [ 0#u64, 1#u64, 2#u64, 3#u64 ]) s3

/-- [pingo::stream::{pingo::stream::Four}::shake256]: loop body 1:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.shake256_loop0_loop0.body
  (input : Slice (Array Std.U64 4#usize)) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 25#usize)) (Array (Array Std.U64 4#usize) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some l =>
    let a1 ← Slice.index_usize input w
    let i ← Array.index_usize a1 l
    let i1 ← w % stream.WORDS
    let a2 ← Array.index_usize a i1
    let i2 ← Array.index_usize a2 l
    let i3 ← lift (i2 ^^^ i)
    let (a3, index_mut_back) ← Array.index_mut_usize a i1
    let a4 ← Array.update a3 l i3
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [pingo::stream::{pingo::stream::Four}::shake256]: loop 1:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.shake256_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (input : Slice (Array Std.U64 4#usize))
  (a : Array (Array Std.U64 4#usize) 25#usize) (w : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 25#usize)
  := do
  loop
    (fun (iter1, a1) => stream.Four.shake256_loop0_loop0.body input w iter1 a1)
    (iter, a)

/-- [pingo::stream::{pingo::stream::Four}::shake256]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.shake256_loop0.body
  (input : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 25#usize)
  (a1 : Array (Array Std.U64 4#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 25#usize) × (Array (Array Std.U64 4#usize) 25#usize)) ((Array
    (Array Std.U64 4#usize) 25#usize) × (Array (Array Std.U64 4#usize)
    25#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some w =>
    let a2 ←
      stream.Four.shake256_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } input a w
    let i ← w % stream.WORDS
    let i1 ← stream.WORDS - 1#usize
    if i = i1
    then let (a3, a4) ← stream.permute a2 a1
         ok (cont (iter1, a3, a4))
    else ok (cont (iter1, a2, a1))

/-- [pingo::stream::{pingo::stream::Four}::shake256]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.shake256_loop0
  (iter : core.ops.range.Range Std.Usize)
  (input : Slice (Array Std.U64 4#usize))
  (a : Array (Array Std.U64 4#usize) 25#usize)
  (a1 : Array (Array Std.U64 4#usize) 25#usize) :
  Result ((Array (Array Std.U64 4#usize) 25#usize) × (Array (Array Std.U64
    4#usize) 25#usize))
  := do
  loop
    (fun (iter1, a2, a3) => stream.Four.shake256_loop0.body input iter1 a2 a3)
    (iter, a, a1)

/-- [pingo::stream::{pingo::stream::Four}::shake256]: loop body 2:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.shake256_loop1.body
  (input : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 25#usize)) (Array (Array Std.U64 4#usize) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some l =>
    let i := Slice.len input
    let i1 ← i % stream.WORDS
    let a1 ← Array.index_usize a i1
    let i2 ← Array.index_usize a1 l
    let i3 ← lift (i2 ^^^ 31#u64)
    let (a2, index_mut_back) ← Array.index_mut_usize a i1
    let a3 ← Array.update a2 l i3
    let i4 ← 128#u64 <<< 56#i32
    let i5 ← stream.WORDS - 1#usize
    let a4 := index_mut_back a3
    let a5 ← Array.index_usize a4 i5
    let i6 ← Array.index_usize a5 l
    let i7 ← lift (i6 ^^^ i4)
    let (a6, index_mut_back1) ← Array.index_mut_usize a4 i5
    let a7 ← Array.update a6 l i7
    let a8 := index_mut_back1 a7
    ok (cont (iter1, a8))

/-- [pingo::stream::{pingo::stream::Four}::shake256]: loop 2:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.shake256_loop1
  (iter : core.ops.range.Range Std.Usize)
  (input : Slice (Array Std.U64 4#usize))
  (a : Array (Array Std.U64 4#usize) 25#usize) :
  Result (Array (Array Std.U64 4#usize) 25#usize)
  := do
  loop
    (fun (iter1, a1) => stream.Four.shake256_loop1.body input iter1 a1)
    (iter, a)

/-- [pingo::stream::{pingo::stream::Four}::shake256]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.shake256
  (input : Slice (Array Std.U64 4#usize)) : Result stream.Four := do
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 25#usize a
  let a2 := Array.repeat 4#usize 0#u64
  let a3 := Array.repeat 25#usize a2
  let i := Slice.len input
  let (a4, a5) ←
    stream.Four.shake256_loop0 { start := 0#usize, «end» := i } input a1 a3
  let a6 ←
    stream.Four.shake256_loop1 { start := 0#usize, «end» := stream.LANES }
      input a4
  ok { state := a6, between := a5 }

/-- Trait implementation: [pingo::stream::{impl core::ops::drop::Drop for pingo::stream::Four}]
    Source: 'glaze/shared/src/stream.rs' -/
@[reducible]
def _root_.pingo.stream.Four.Insts.CoreOpsDropDrop : core.ops.drop.Drop stream.Four := {
  drop := stream.Four.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [pingo::stream::{impl core::ops::drop::Drop for pingo::stream::Start}]
    Source: 'glaze/shared/src/stream.rs' -/
@[reducible]
def _root_.pingo.stream.Start.Insts.CoreOpsDropDrop : core.ops.drop.Drop stream.Start := {
  drop := stream.Start.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop body 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.labelled_loop0.body
  (iter : core.ops.range.Range Std.Usize) (label : stream.Label)
  (out : stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Label ×
    stream.Four) stream.Four)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize label i
    let a := Array.repeat 4#usize i1
    let a1 ← Array.update out.state i a
    ok (cont (iter1, label, { out with state := a1 }))

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop 0:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.labelled_loop0
  (iter : core.ops.range.Range Std.Usize) (label : stream.Label)
  (out : stream.Four) :
  Result stream.Four
  := do
  loop
    (fun (iter1, label1, out1) => stream.Four.labelled_loop0.body iter1 label1
      out1)
    (iter, label, out)

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop body 2:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.labelled_loop1_loop0.body
  (input : Array (Array Std.U64 4#usize) 17#usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four)
    stream.Four)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Array.index_usize input w
    let i ← Array.index_usize a l
    let a1 ← Array.index_usize out.state w
    let i1 ← Array.index_usize a1 l
    let i2 ← lift (i1 ^^^ i)
    let (a2, index_mut_back) ← Array.index_mut_usize out.state w
    let a3 ← Array.update a2 l i2
    let a4 := index_mut_back a3
    ok (cont (iter1, { out with state := a4 }))

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop 2:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.labelled_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U64 4#usize) 17#usize) (out : stream.Four)
  (w : Std.Usize) :
  Result stream.Four
  := do
  loop
    (fun (iter1, out1) => stream.Four.labelled_loop1_loop0.body input w iter1
      out1)
    (iter, out)

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop body 1:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.labelled_loop1.body
  (input : Array (Array Std.U64 4#usize) 17#usize)
  (iter : core.ops.range.Range Std.Usize) (out : stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four)
    stream.Four)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let out1 ←
      stream.Four.labelled_loop1_loop0
        { start := 0#usize, «end» := stream.LANES } input out w
    ok (cont (iter1, out1))

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop 1:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.labelled_loop1
  (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U64 4#usize) 17#usize) (out : stream.Four) :
  Result stream.Four
  := do
  loop
    (fun (iter1, out1) => stream.Four.labelled_loop1.body input iter1 out1)
    (iter, out)

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop body 3:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop_body]
def _root_.pingo.stream.Four.labelled_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 25#usize)) (Array (Array Std.U64 4#usize) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some l =>
    let a1 ← Array.index_usize a 0#usize
    let i ← Array.index_usize a1 l
    let i1 ← lift (i ^^^ 4#u64)
    let (a2, index_mut_back) ← Array.index_mut_usize a 0#usize
    let a3 ← Array.update a2 l i1
    let i2 ← 128#u64 <<< 56#i32
    let i3 ← stream.WORDS - 1#usize
    let a4 := index_mut_back a3
    let a5 ← Array.index_usize a4 i3
    let i4 ← Array.index_usize a5 l
    let i5 ← lift (i4 ^^^ i2)
    let (a6, index_mut_back1) ← Array.index_mut_usize a4 i3
    let a7 ← Array.update a6 l i5
    let a8 := index_mut_back1 a7
    ok (cont (iter1, a8))

/-- [pingo::stream::{pingo::stream::Four}::labelled]: loop 3:
    Source: 'glaze/shared/src/stream.rs' -/
@[rust_loop]
def _root_.pingo.stream.Four.labelled_loop2
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 25#usize) :
  Result (Array (Array Std.U64 4#usize) 25#usize)
  := do
  loop
    (fun (iter1, a1) => stream.Four.labelled_loop2.body iter1 a1)
    (iter, a)

/-- [pingo::stream::{pingo::stream::Four}::labelled]:
    Source: 'glaze/shared/src/stream.rs' -/
def _root_.pingo.stream.Four.labelled
  (label : stream.Label) (input : Array (Array Std.U64 4#usize) 17#usize) :
  Result stream.Four
  := do
  let out ← stream.Four.idle
  let out1 ←
    stream.Four.labelled_loop0 { start := 0#usize, «end» := 25#usize } label
      out
  let out2 ←
    stream.Four.labelled_loop1 { start := 0#usize, «end» := stream.WORDS }
      input out1
  let (a, a1) ← stream.permute out2.state out2.between
  let a2 ←
    stream.Four.labelled_loop2 { start := 0#usize, «end» := stream.LANES } a
  ok { state := a2, between := a1 }

end pingo
