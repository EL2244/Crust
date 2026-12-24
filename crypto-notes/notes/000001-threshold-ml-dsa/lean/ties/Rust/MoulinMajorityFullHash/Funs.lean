-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFullHash.Types
import Rust.MoulinMajorityFullHash.Models
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full_hash

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- [moulin_majority_full::hash::TURNS]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full_hash.hash.TURNS : Array Std.U32 25#usize :=
  Array.make 25#usize [
    0#u32, 1#u32, 62#u32, 28#u32, 27#u32, 36#u32, 44#u32, 6#u32, 55#u32,
    20#u32, 3#u32, 10#u32, 43#u32, 25#u32, 39#u32, 41#u32, 45#u32, 15#u32,
    21#u32, 8#u32, 18#u32, 2#u32, 61#u32, 56#u32, 14#u32
    ]

/-- [moulin_majority_full::hash::CONSTANTS]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.CONSTANTS_loop.body
  (constants : Array Std.U64 24#usize) (register : Std.U8) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 24#usize) × Std.U8 × Std.Usize) (Array
    Std.U64 24#usize))
  := do
  let i1 ← 7#usize * 24#usize
  if i < i1
  then
    let i2 ← lift (UScalar.cast .U64 register)
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← i % 7#usize
    let i5 ← 1#i32 <<< i4
    let i6 ← i5 - 1#i32
    let i7 ← i3 <<< i6
    let i8 ← i / 7#usize
    let i9 ← Array.index_usize constants i8
    let i10 ← lift (i9 ||| i7)
    let a ← Array.update constants i8 i10
    let i11 ← register <<< 1#i32
    let i12 ← register >>> 7#i32
    let i13 ← i12 * 113#u8
    let register1 ← lift (i11 ^^^ i13)
    let i14 ← i + 1#usize
    ok (cont (a, register1, i14))
  else ok (done constants)

/-- [moulin_majority_full::hash::CONSTANTS]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.CONSTANTS_loop
  (constants : Array Std.U64 24#usize) (register : Std.U8) (i : Std.Usize) :
  Result (Array Std.U64 24#usize)
  := do
  loop
    (fun (constants1, register1, i1) => hash.CONSTANTS_loop.body constants1
      register1 i1)
    (constants, register, i)

/-- [moulin_majority_full::hash::CONSTANTS]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full_hash.hash.CONSTANTS : Result (Array Std.U64 24#usize) :=
  let constants := Array.repeat 24#usize 0#u64
  hash.CONSTANTS_loop constants 1#u8 0#usize

/-- [moulin_majority_full::hash::row]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.row
  (STATES : Std.Usize) (a : Slice Std.U64) (d : Array Std.U64 5#usize)
  (next : Slice Std.U64) (l : Std.Usize) (y : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i ← 3#usize * y
  let i1 ← 0#usize + i
  let i2 ← i1 % 5#usize
  let i3 ← 5#usize * 0#usize
  let i4 ← i2 + i3
  let i5 ← 3#usize * y
  let i6 ← 1#usize + i5
  let i7 ← i6 % 5#usize
  let i8 ← 5#usize * 1#usize
  let i9 ← i7 + i8
  let i10 ← 3#usize * y
  let i11 ← 2#usize + i10
  let i12 ← i11 % 5#usize
  let i13 ← 5#usize * 2#usize
  let i14 ← i12 + i13
  let i15 ← 3#usize * y
  let i16 ← 3#usize + i15
  let i17 ← i16 % 5#usize
  let i18 ← 5#usize * 3#usize
  let i19 ← i17 + i18
  let i20 ← 3#usize * y
  let i21 ← 4#usize + i20
  let i22 ← i21 % 5#usize
  let i23 ← 5#usize * 4#usize
  let i24 ← i22 + i23
  let i25 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 0#usize
  let i26 ← STATES * i25
  let i27 ← i26 + l
  let i28 ← Slice.index_usize a i27
  let i29 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 0#usize
  let i30 ← i29 % 5#usize
  let i31 ← Array.index_usize d i30
  let i32 ← lift (i28 ^^^ i31)
  let i33 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 0#usize
  let i34 ← Array.index_usize hash.TURNS i33
  let i35 ← lift (core.num.U64.rotate_left i32 i34)
  let i36 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i37 ← STATES * i36
  let i38 ← i37 + l
  let i39 ← Slice.index_usize a i38
  let i40 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i41 ← i40 % 5#usize
  let i42 ← Array.index_usize d i41
  let i43 ← lift (i39 ^^^ i42)
  let i44 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i45 ← Array.index_usize hash.TURNS i44
  let i46 ← lift (core.num.U64.rotate_left i43 i45)
  let i47 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i48 ← STATES * i47
  let i49 ← i48 + l
  let i50 ← Slice.index_usize a i49
  let i51 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i52 ← i51 % 5#usize
  let i53 ← Array.index_usize d i52
  let i54 ← lift (i50 ^^^ i53)
  let i55 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i56 ← Array.index_usize hash.TURNS i55
  let i57 ← lift (core.num.U64.rotate_left i54 i56)
  let i58 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i59 ← STATES * i58
  let i60 ← i59 + l
  let i61 ← Slice.index_usize a i60
  let i62 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i63 ← i62 % 5#usize
  let i64 ← Array.index_usize d i63
  let i65 ← lift (i61 ^^^ i64)
  let i66 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i67 ← Array.index_usize hash.TURNS i66
  let i68 ← lift (core.num.U64.rotate_left i65 i67)
  let i69 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i70 ← STATES * i69
  let i71 ← i70 + l
  let i72 ← Slice.index_usize a i71
  let i73 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i74 ← i73 % 5#usize
  let i75 ← Array.index_usize d i74
  let i76 ← lift (i72 ^^^ i75)
  let i77 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i78 ← Array.index_usize hash.TURNS i77
  let i79 ← lift (core.num.U64.rotate_left i76 i78)
  let i80 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) 0#usize
  let i81 ← 0#usize + 1#usize
  let i82 ← i81 % 5#usize
  let i83 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i82
  let i84 ← lift (~~~ i83)
  let i85 ← 0#usize + 2#usize
  let i86 ← i85 % 5#usize
  let i87 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i86
  let i88 ← lift (i84 &&& i87)
  let i89 ← 5#usize * y
  let i90 ← 0#usize + i89
  let i91 ← STATES * i90
  let i92 ← i91 + l
  let i93 ← lift (i80 ^^^ i88)
  let next1 ← Slice.update next i92 i93
  let i94 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) 1#usize
  let i95 ← 1#usize + 1#usize
  let i96 ← i95 % 5#usize
  let i97 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i96
  let i98 ← lift (~~~ i97)
  let i99 ← 1#usize + 2#usize
  let i100 ← i99 % 5#usize
  let i101 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i100
  let i102 ← lift (i98 &&& i101)
  let i103 ← 5#usize * y
  let i104 ← 1#usize + i103
  let i105 ← STATES * i104
  let i106 ← i105 + l
  let i107 ← lift (i94 ^^^ i102)
  let next2 ← Slice.update next1 i106 i107
  let i108 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) 2#usize
  let i109 ← 2#usize + 1#usize
  let i110 ← i109 % 5#usize
  let i111 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i110
  let i112 ← lift (~~~ i111)
  let i113 ← 2#usize + 2#usize
  let i114 ← i113 % 5#usize
  let i115 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i114
  let i116 ← lift (i112 &&& i115)
  let i117 ← 5#usize * y
  let i118 ← 2#usize + i117
  let i119 ← STATES * i118
  let i120 ← i119 + l
  let i121 ← lift (i108 ^^^ i116)
  let next3 ← Slice.update next2 i120 i121
  let i122 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) 3#usize
  let i123 ← 3#usize + 1#usize
  let i124 ← i123 % 5#usize
  let i125 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i124
  let i126 ← lift (~~~ i125)
  let i127 ← 3#usize + 2#usize
  let i128 ← i127 % 5#usize
  let i129 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i128
  let i130 ← lift (i126 &&& i129)
  let i131 ← 5#usize * y
  let i132 ← 3#usize + i131
  let i133 ← STATES * i132
  let i134 ← i133 + l
  let i135 ← lift (i122 ^^^ i130)
  let next4 ← Slice.update next3 i134 i135
  let i136 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) 4#usize
  let i137 ← 4#usize + 1#usize
  let i138 ← i137 % 5#usize
  let i139 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i138
  let i140 ← lift (~~~ i139)
  let i141 ← 4#usize + 2#usize
  let i142 ← i141 % 5#usize
  let i143 ←
    Array.index_usize (Array.make 5#usize [ i35, i46, i57, i68, i79 ]) i142
  let i144 ← lift (i140 &&& i143)
  let i145 ← 5#usize * y
  let i146 ← 4#usize + i145
  let i147 ← STATES * i146
  let i148 ← i147 + l
  let i149 ← lift (i136 ^^^ i144)
  Slice.update next4 i148 i149

/-- [moulin_majority_full::hash::column]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.column
  (STATES : Std.Usize) (a : Slice Std.U64) (l : Std.Usize) (x : Std.Usize) :
  Result Std.U64
  := do
  let i ← STATES * x
  let «at» ← i + l
  let i1 ← Slice.index_usize a «at»
  let i2 ← 5#usize * STATES
  let i3 ← «at» + i2
  let i4 ← Slice.index_usize a i3
  let i5 ← lift (i1 ^^^ i4)
  let i6 ← 10#usize * STATES
  let i7 ← «at» + i6
  let i8 ← Slice.index_usize a i7
  let i9 ← lift (i5 ^^^ i8)
  let i10 ← 15#usize * STATES
  let i11 ← «at» + i10
  let i12 ← Slice.index_usize a i11
  let i13 ← lift (i9 ^^^ i12)
  let i14 ← 20#usize * STATES
  let i15 ← «at» + i14
  let i16 ← Slice.index_usize a i15
  ok (i13 ^^^ i16)

/-- [moulin_majority_full::hash::turn]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.turn
  (STATES : Std.Usize) (a : Slice Std.U64) (next : Slice Std.U64)
  (l : Std.Usize) (constant : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← hash.column STATES a l 0#usize
  let i1 ← hash.column STATES a l 1#usize
  let i2 ← hash.column STATES a l 2#usize
  let i3 ← hash.column STATES a l 3#usize
  let i4 ← hash.column STATES a l 4#usize
  let i5 ← 0#usize + 4#usize
  let i6 ← i5 % 5#usize
  let i7 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i6
  let i8 ← 0#usize + 1#usize
  let i9 ← i8 % 5#usize
  let i10 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i9
  let i11 ← lift (core.num.U64.rotate_left i10 1#u32)
  let i12 ← lift (i7 ^^^ i11)
  let i13 ← 1#usize + 4#usize
  let i14 ← i13 % 5#usize
  let i15 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i14
  let i16 ← 1#usize + 1#usize
  let i17 ← i16 % 5#usize
  let i18 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i17
  let i19 ← lift (core.num.U64.rotate_left i18 1#u32)
  let i20 ← lift (i15 ^^^ i19)
  let i21 ← 2#usize + 4#usize
  let i22 ← i21 % 5#usize
  let i23 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i22
  let i24 ← 2#usize + 1#usize
  let i25 ← i24 % 5#usize
  let i26 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i25
  let i27 ← lift (core.num.U64.rotate_left i26 1#u32)
  let i28 ← lift (i23 ^^^ i27)
  let i29 ← 3#usize + 4#usize
  let i30 ← i29 % 5#usize
  let i31 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i30
  let i32 ← 3#usize + 1#usize
  let i33 ← i32 % 5#usize
  let i34 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i33
  let i35 ← lift (core.num.U64.rotate_left i34 1#u32)
  let i36 ← lift (i31 ^^^ i35)
  let i37 ← 4#usize + 4#usize
  let i38 ← i37 % 5#usize
  let i39 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i38
  let i40 ← 4#usize + 1#usize
  let i41 ← i40 % 5#usize
  let i42 ← Array.index_usize (Array.make 5#usize [ i, i1, i2, i3, i4 ]) i41
  let i43 ← lift (core.num.U64.rotate_left i42 1#u32)
  let i44 ← lift (i39 ^^^ i43)
  let next1 ←
    hash.row STATES a (Array.make 5#usize [ i12, i20, i28, i36, i44 ]) next l
      0#usize
  let next2 ←
    hash.row STATES a (Array.make 5#usize [ i12, i20, i28, i36, i44 ]) next1 l
      1#usize
  let next3 ←
    hash.row STATES a (Array.make 5#usize [ i12, i20, i28, i36, i44 ]) next2 l
      2#usize
  let next4 ←
    hash.row STATES a (Array.make 5#usize [ i12, i20, i28, i36, i44 ]) next3 l
      3#usize
  let next5 ←
    hash.row STATES a (Array.make 5#usize [ i12, i20, i28, i36, i44 ]) next4 l
      4#usize
  let i45 ← Slice.index_usize next5 l
  let i46 ← lift (i45 ^^^ constant)
  Slice.update next5 l i46

/-- [moulin_majority_full::hash::round]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.round_loop.body
  (STATES : Std.Usize) (a : Slice Std.U64) (constant : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (next : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some l =>
    let next1 ← hash.turn STATES a next l constant
    ok (cont (iter1, next1))

/-- [moulin_majority_full::hash::round]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.round_loop
  (STATES : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) (next : Slice Std.U64) (constant : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, next1) => hash.round_loop.body STATES a constant iter1 next1)
    (iter, next)

/-- [moulin_majority_full::hash::round]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.hash.round
  (STATES : Std.Usize) (a : Slice Std.U64) (next : Slice Std.U64)
  (constant : Std.U64) :
  Result (Slice Std.U64)
  := do
  hash.round_loop STATES { start := 0#usize, «end» := STATES } a next constant

/-- [moulin_majority_full::hash::permute]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.permute_loop.body
  (STATES : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (states : Slice Std.U64) (between : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64)) ((Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, between))
  | some i =>
    let a ← hash.CONSTANTS
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize a i1
    let between1 ← hash.round STATES states between i2
    let a1 ← hash.CONSTANTS
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize a1 i4
    let states1 ← hash.round STATES between1 states i5
    ok (cont (iter1, states1, between1))

/-- [moulin_majority_full::hash::permute]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.permute_loop
  (STATES : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (states : Slice Std.U64) (between : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, states1, between1) => hash.permute_loop.body STATES iter1
      states1 between1)
    (iter, states, between)

/-- [moulin_majority_full::hash::permute]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.permute
  (STATES : Std.Usize) (states : Slice Std.U64) (between : Slice Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64))
  := do
  let i := Slice.len states
  let i1 ← 25#usize * STATES
  massert (i = i1)
  let i2 := Slice.len between
  let i3 ← 25#usize * STATES
  massert (i2 = i3)
  hash.permute_loop STATES { start := 0#usize, «end» := 12#usize } states
    between

/-- [moulin_majority_full::hash::word_at]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.word_at
  (bytes : Slice Std.U8) («from» : Std.Usize) : Result Std.U64 := do
  let word := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
  let i ← «from» + 8#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «from», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let word1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes word1)

/-- [moulin_majority_full::secret::{impl core::ops::drop::Drop for moulin_majority_full::secret::Secret<T>}::drop]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full_hash.secret.Secret.Insts.CoreOpsDropDrop.drop
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result (secret.Secret T)
  := do
  let t ← WipeInst.wipe self
  ok t

/-- Trait implementation: [moulin_majority_full::secret::{impl moulin_majority_full::secret::Wipe for alloc::vec::Vec<T>}]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe {T : Type}
  (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) : secret.Wipe
  (alloc.vec.Vec T) := {
  wipe := alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe.wipe
    zeroizeDefaultIsZeroesInst
}

/-- [moulin_majority_full::secret::{moulin_majority_full::secret::Secret<T>}::new]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full_hash.secret.Secret.new
  {T : Type} (WipeInst : secret.Wipe T) (value : T) :
  Result (secret.Secret T)
  := do
  ok value

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::new]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.new (rate : Std.Usize) : Result hash.Sponge := do
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 25#usize
  let s ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  ok { state := s, rate, «at» := 0#usize }

/-- [moulin_majority_full::secret::{impl core::ops::deref::DerefMut<T> for moulin_majority_full::secret::Secret<T>}::deref_mut]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full_hash.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result (T × (T → secret.Secret T))
  := do
  let back := fun t => t
  ok (self, back)

/-- [moulin_majority_full::secret::{impl moulin_majority_full::secret::Wipe for [T; N]}::wipe]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full_hash.Array.Insts.Moulin_majority_fullSecretWipe.wipe
  {T : Type} {N : Std.Usize} (zeroizeZeroizeInst : zeroize.Zeroize T)
  (self : Array T N) :
  Result (Array T N)
  := do
  Array.Insts.ZeroizeZeroize.zeroize zeroizeZeroizeInst self

/-- Trait implementation: [moulin_majority_full::secret::{impl moulin_majority_full::secret::Wipe for [T; N]}]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.Array.Insts.Moulin_majority_fullSecretWipe {T : Type} (N : Std.Usize)
  (zeroizeZeroizeInst : zeroize.Zeroize T) : secret.Wipe (Array T N) := {
  wipe := Array.Insts.Moulin_majority_fullSecretWipe.wipe zeroizeZeroizeInst
}

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::permute]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.permute (self : hash.Sponge) : Result hash.Sponge := do
  let a := Array.repeat 25#usize 0#u64
  let between ←
    secret.Secret.new (Array.Insts.Moulin_majority_fullSecretWipe 25#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.state
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (a1, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.Moulin_majority_fullSecretWipe 25#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) between
  let (s1, _) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a1 ()
  let (s2, _) ← hash.permute 1#usize s s1
  let v1 := deref_mut_back1 s2
  let s3 := deref_mut_back v1
  ok { self with state := s3, «at» := 0#usize }

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::take]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.take
  (self : hash.Sponge) (bytes : Slice Std.U8) («from» : Std.Usize) :
  Result (Std.Usize × hash.Sponge)
  := do
  let i ← self.at % 8#usize
  let count ←
    if i = 0#usize
    then
      do
      let i1 := Slice.len bytes
      let i2 ← i1 - «from»
      if i2 >= 8#usize
      then ok 8#usize
      else ok 1#usize
    else ok 1#usize
  let s ←
    if count = 8#usize
    then
      do
      let i1 ← hash.word_at bytes «from»
      let (v, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) self.state
      let i2 ← self.at / 8#usize
      let (i3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v i2
      let i4 ← lift (i3 ^^^ i1)
      let v1 := index_mut_back i4
      ok (deref_mut_back v1)
    else
      do
      let i1 ← Slice.index_usize bytes «from»
      let i2 ← lift (UScalar.cast .U64 i1)
      let i3 ← self.at % 8#usize
      let i4 ← 8#usize * i3
      let i5 ← i2 <<< i4
      let (v, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U64.Insts.ZeroizeDefaultIsZeroes) self.state
      let i6 ← self.at / 8#usize
      let (i7, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v i6
      let i8 ← lift (i7 ^^^ i5)
      let v1 := index_mut_back i8
      ok (deref_mut_back v1)
  let i1 ← self.at + count
  if i1 = self.rate
  then
    let self1 ← hash.Sponge.permute { self with state := s, «at» := i1 }
    ok (count, self1)
  else ok (count, { self with state := s, «at» := i1 })

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::absorb]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.Sponge.absorb_loop.body
  (bytes : Slice Std.U8) (self : hash.Sponge) («from» : Std.Usize) :
  Result (ControlFlow (hash.Sponge × Std.Usize) hash.Sponge)
  := do
  let i := Slice.len bytes
  if «from» < i
  then
    let (i1, self1) ← hash.Sponge.take self bytes «from»
    let from1 ← «from» + i1
    ok (cont (self1, from1))
  else ok (done self)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::absorb]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.Sponge.absorb_loop
  (self : hash.Sponge) (bytes : Slice Std.U8) («from» : Std.Usize) :
  Result hash.Sponge
  := do
  loop
    (fun (self1, from1) => hash.Sponge.absorb_loop.body bytes self1 from1)
    (self, «from»)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::absorb]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.hash.Sponge.absorb
  (self : hash.Sponge) (bytes : Slice Std.U8) : Result hash.Sponge := do
  hash.Sponge.absorb_loop self bytes 0#usize

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::absorb_all]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.absorb_all
  (self : hash.Sponge) (parts : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result hash.Sponge
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let self1 ← hash.Sponge.absorb self s
    let i1 ← «from» + 1#usize
    hash.Sponge.absorb_all self1 parts i1
  else ok self
partial_fixpoint

/-- [moulin_majority_full::hash::left_encode]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.left_encode (x : Std.U64) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (core.num.U64.leading_zeros x)
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 / 8#usize
  let skip ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 7#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 9#usize
  let i3 ← lift (UScalar.cast .U8 skip)
  let i4 ← 8#u8 - i3
  let out1 ← alloc.vec.Vec.push out i4
  let a ← lift (core.num.U64.to_be_bytes x)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
      { start := skip }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [moulin_majority_full::hash::prefix]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.prefix (length : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast .U64 length)
  let i1 ← 8#u64 * i
  hash.left_encode i1

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::string]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.string
  (self : hash.Sponge) (bytes : Slice Std.U8) : Result hash.Sponge := do
  let i := Slice.len bytes
  let v ← hash.prefix i
  let s := alloc.vec.Vec.deref v
  let self1 ← hash.Sponge.absorb self s
  hash.Sponge.absorb self1 bytes

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::strings]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.strings
  (self : hash.Sponge) (parts : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result hash.Sponge
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let self1 ← hash.Sponge.string self s
    let i1 ← «from» + 1#usize
    hash.Sponge.strings self1 parts i1
  else ok self
partial_fixpoint

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::block]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.block
  (self : hash.Sponge) (strings : Slice (Slice Std.U8)) :
  Result hash.Sponge
  := do
  let i ← lift (UScalar.cast .U64 self.rate)
  let v ← hash.left_encode i
  let s := alloc.vec.Vec.deref v
  let self1 ← hash.Sponge.absorb self s
  let self2 ← hash.Sponge.strings self1 strings 0#usize
  if self2.at != 0#usize
  then hash.Sponge.permute self2
  else ok self2

/-- [moulin_majority_full::secret::{impl core::ops::deref::Deref<T> for moulin_majority_full::secret::Secret<T>}::deref]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full_hash.secret.Secret.Insts.CoreOpsDerefDeref.deref
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result T
  := do
  ok self

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::lay]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.Sponge.lay_loop.body
  (s : secret.Secret (alloc.vec.Vec Std.U64)) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done states)
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ← 4#usize * i
    let i3 ← i2 + lane
    let s1 ← Slice.update states i3 i1
    ok (cont (iter1, s1))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::lay]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.Sponge.lay_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec Std.U64)) (states : Slice Std.U64)
  (lane : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, states1) => hash.Sponge.lay_loop.body s lane iter1 states1)
    (iter, states)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::lay]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.lay
  (self : hash.Sponge) (states : Slice Std.U64) (lane : Std.Usize) :
  Result (Slice Std.U64)
  := do
  massert (self.at = 136#usize)
  hash.Sponge.lay_loop { start := 0#usize, «end» := 25#usize } self.state
    states lane

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::new]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Stream.new
  (sponge : hash.Sponge) (held : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result hash.Stream
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) held
  let i := alloc.vec.Vec.len v
  ok { sponge, held, «at» := i }

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Sponge}::finish]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Sponge.finish
  (self : hash.Sponge) (domain : Std.U8) : Result hash.Stream := do
  let i ← lift (UScalar.cast .U64 domain)
  let i1 ← self.at % 8#usize
  let i2 ← 8#usize * i1
  let i3 ← i <<< i2
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.state
  let i4 ← self.at / 8#usize
  let (i5, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
      i4
  let i6 ← lift (i5 ^^^ i3)
  let i7 ← 128#u64 <<< 56#i32
  let v1 := index_mut_back i6
  let s := deref_mut_back v1
  let (v2, deref_mut_back1) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) s
  let i8 ← self.rate / 8#usize
  let i9 ← i8 - 1#usize
  let (i10, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v2
      i9
  let i11 ← lift (i10 ^^^ i7)
  let v3 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 self.rate
  let held ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let v4 := index_mut_back1 i11
  let s1 := deref_mut_back1 v4
  hash.Stream.new { self with state := s1, «at» := self.rate } held

/-- [moulin_majority_full::hash::PREFIX]
    Source: 'moulin/majority-full/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full_hash.hash.PREFIX : Slice Std.U8 :=
  Array.to_slice
    (Array.make 11#usize [
      109#u8, 111#u8, 117#u8, 108#u8, 105#u8, 110#u8, 45#u8, 109#u8, 47#u8,
      49#u8, 47#u8
      ])

/-- [moulin_majority_full::hash::label]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.label (label : Str) : Result (alloc.vec.Vec Std.U8) := do
  let s ← core.hint.black_box hash.PREFIX
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← core.str.Str.as_bytes label
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::refill]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.Stream.refill_loop.body
  (s : hash.Sponge) (iter : core.ops.range.Range Std.Usize)
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.U8))) (hash.Sponge × (secret.Secret (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, s1))
  | some i =>
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s1
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i1, «end» := i3 }
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) s.state
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s3 ← lift (Array.to_slice a)
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
    let v2 := index_mut_back s4
    let s5 := deref_mut_back v2
    ok (cont (iter1, s5))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::refill]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.Stream.refill_loop
  (iter : core.ops.range.Range Std.Usize) (s : hash.Sponge)
  (s1 : secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (hash.Sponge × (secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, s2) => hash.Stream.refill_loop.body s iter1 s2)
    (iter, s1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::refill]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Stream.refill (self : hash.Stream) : Result hash.Stream := do
  let s ← hash.Sponge.permute self.sponge
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.held
  let i := alloc.vec.Vec.len v
  let i1 ← i / 8#usize
  let (s1, s2) ←
    hash.Stream.refill_loop { start := 0#usize, «end» := i1 } s self.held
  ok { sponge := s1, held := s2, «at» := 0#usize }

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::part]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Stream.part
  (self : hash.Stream) (out : Slice Std.U8) (done1 : Std.Usize) :
  Result (Std.Usize × hash.Stream × (Slice Std.U8))
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.held
  let i := alloc.vec.Vec.len v
  let self1 ← if self.at = i
              then hash.Stream.refill self
              else ok self
  let i1 := Slice.len out
  let wanted ← i1 - done1
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self1.held
  let i2 := alloc.vec.Vec.len v1
  let left ← i2 - self1.at
  let count ← if wanted < left
              then ok wanted
              else ok left
  let i3 ← done1 + count
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
      { start := done1, «end» := i3 }
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self1.held
  let i4 ← self1.at + count
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v2
      { start := self1.at, «end» := i4 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i5 ← self1.at + count
  let out1 := index_mut_back s2
  ok (count, { self1 with «at» := i5 }, out1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::read]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.Stream.read_loop.body
  (self : hash.Stream) (out : Slice Std.U8) (done1 : Std.Usize) :
  Result (ControlFlow (hash.Stream × (Slice Std.U8) × Std.Usize) (hash.Stream ×
    (Slice Std.U8)))
  := do
  let i := Slice.len out
  if done1 < i
  then
    let (i1, self1, out1) ← hash.Stream.part self out done1
    let done2 ← done1 + i1
    ok (cont (self1, out1, done2))
  else ok (done (self, out))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::read]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.Stream.read_loop
  (self : hash.Stream) (out : Slice Std.U8) (done1 : Std.Usize) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  loop
    (fun (self1, out1, done2) => hash.Stream.read_loop.body self1 out1 done2)
    (self, out, done1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::read]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.hash.Stream.read
  (self : hash.Stream) (out : Slice Std.U8) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  hash.Stream.read_loop self out 0#usize

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::fill]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Stream.fill
  (self : hash.Stream) (out : Slice Std.U8) :
  Result (hash.Stream × (Slice Std.U8))
  := do
  hash.Stream.read self out

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Stream}::bytes]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Stream.bytes
  (COUNT : Std.Usize) (self : hash.Stream) :
  Result ((Array Std.U8 COUNT) × hash.Stream)
  := do
  let bytes := Array.repeat COUNT 0#u8
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.held
  let i := alloc.vec.Vec.len v
  let i1 ← i - self.at
  if i1 >= COUNT
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.held
    let i2 ← self.at + COUNT
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := self.at, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i3 ← self.at + COUNT
    let bytes1 := to_slice_mut_back s2
    ok (bytes1, { self with «at» := i3 })
  else
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let (self1, s1) ← hash.Stream.fill self s
    let bytes1 := to_slice_mut_back s1
    ok (bytes1, self1)

/-- [moulin_majority_full::hash::sha3]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.sha3
  (label : Slice Std.U8) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← hash.Sponge.new 72#usize
  let sponge1 ← hash.Sponge.string sponge label
  let sponge2 ← hash.Sponge.strings sponge1 parts 0#usize
  let s ← hash.Sponge.finish sponge2 6#u8
  let (a, _) ← hash.Stream.bytes 64#usize s
  ok a

/-- [moulin_majority_full::hash::hash]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.hash
  («name» : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let v ← hash.label «name»
  let s := alloc.vec.Vec.deref v
  hash.sha3 s parts

/-- [moulin_majority_full::hash::hash_owned]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.hash_owned_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (sponge : hash.Sponge) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Sponge)
    hash.Sponge)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sponge)
  | some i =>
    let v ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let sponge1 ← hash.Sponge.string sponge s
    ok (cont (iter1, sponge1))

/-- [moulin_majority_full::hash::hash_owned]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.hash_owned_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (sponge : hash.Sponge) :
  Result hash.Sponge
  := do
  loop
    (fun (iter1, sponge1) => hash.hash_owned_loop.body parts iter1 sponge1)
    (iter, sponge)

/-- [moulin_majority_full::hash::hash_owned]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.hash_owned
  («name» : Str) (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← hash.Sponge.new 72#usize
  let v ← hash.label «name»
  let s := alloc.vec.Vec.deref v
  let sponge1 ← hash.Sponge.string sponge s
  let i := Slice.len parts
  let sponge2 ←
    hash.hash_owned_loop { start := 0#usize, «end» := i } parts sponge1
  let s1 ← hash.Sponge.finish sponge2 6#u8
  let (a, _) ← hash.Stream.bytes 64#usize s1
  ok a

/-- [moulin_majority_full::hash::add_block]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.add_block_loop.body
  (lane : Std.Usize) (block : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 100#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    100#usize)) (Array Std.U64 100#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← hash.word_at block i1
    let i3 ← 4#usize * i
    let i4 ← i3 + lane
    let i5 ← Array.index_usize state i4
    let i6 ← lift (i5 ^^^ i2)
    let a ← Array.update state i4 i6
    ok (cont (iter1, a))

/-- [moulin_majority_full::hash::add_block]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.add_block_loop
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 100#usize)
  (lane : Std.Usize) (block : Slice Std.U8) :
  Result (Array Std.U64 100#usize)
  := do
  loop
    (fun (iter1, state1) => hash.add_block_loop.body lane block iter1 state1)
    (iter, state)

/-- [moulin_majority_full::hash::add_block]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.hash.add_block
  (state : Array Std.U64 100#usize) (lane : Std.Usize) (block : Slice Std.U8) :
  Result (Array Std.U64 100#usize)
  := do
  hash.add_block_loop { start := 0#usize, «end» := 17#usize } state lane block

/-- [moulin_majority_full::hash::lanes]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.lanes_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U64 100#usize) (between : Array Std.U64 100#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    100#usize) × (Array Std.U64 100#usize)) ((Array Std.U64 100#usize) × (Array
    Std.U64 100#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (state, between))
  | some block =>
    let i ← block % 4#usize
    let i1 ← 136#usize * block
    let i2 ← 136#usize * block
    let i3 ← i2 + 136#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let state1 ← hash.add_block state i s
    let i4 ← block % 4#usize
    if i4 = 3#usize
    then
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut state1)
      let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut between)
      let (s3, s4) ← hash.permute 4#usize s1 s2
      let between1 := to_slice_mut_back1 s4
      let state2 := to_slice_mut_back s3
      ok (cont (iter1, state2, between1))
    else ok (cont (iter1, state1, between))

/-- [moulin_majority_full::hash::lanes]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (state : Array Std.U64 100#usize) (between : Array Std.U64 100#usize) :
  Result ((Array Std.U64 100#usize) × (Array Std.U64 100#usize))
  := do
  loop
    (fun (iter1, state1, between1) => hash.lanes_loop0.body bytes iter1 state1
      between1)
    (iter, state, between)

/-- [moulin_majority_full::hash::lanes]: loop body 1:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.lanes_loop1.body
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 100#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    100#usize)) (Array Std.U64 100#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some lane =>
    let i ← Array.index_usize state lane
    let i1 ← lift (i ^^^ 31#u64)
    let state1 ← Array.update state lane i1
    let i2 ← 128#u64 <<< 56#i32
    let i3 ← 64#usize + lane
    let i4 ← Array.index_usize state1 i3
    let i5 ← lift (i4 ^^^ i2)
    let a ← Array.update state1 i3 i5
    ok (cont (iter1, a))

/-- [moulin_majority_full::hash::lanes]: loop 1:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.lanes_loop1
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 100#usize) :
  Result (Array Std.U64 100#usize)
  := do
  loop
    (fun (iter1, state1) => hash.lanes_loop1.body iter1 state1)
    (iter, state)

/-- [moulin_majority_full::hash::lanes]: loop body 2:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.lanes_loop2.body
  (state : Array Std.U64 100#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize state i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [moulin_majority_full::hash::lanes]: loop 2:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.lanes_loop2
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 100#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hash.lanes_loop2.body state iter1 out1)
    (iter, out)

/-- [moulin_majority_full::hash::lanes]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.lanes
  (bytes : Slice Std.U8) (rounds1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let state := Array.repeat 100#usize 0#u64
  let between := Array.repeat 100#usize 0#u64
  let i ← 4#usize * rounds1
  let (state1, between1) ←
    hash.lanes_loop0 { start := 0#usize, «end» := i } bytes state between
  let state2 ← hash.lanes_loop1 { start := 0#usize, «end» := 4#usize } state1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut state2)
  let (s1, _) ← lift (Array.to_slice_mut between1)
  let (s2, _) ← hash.permute 4#usize s s1
  let out := alloc.vec.Vec.with_capacity Std.U8 256#usize
  let state3 := to_slice_mut_back s2
  hash.lanes_loop2 { start := 0#usize, «end» := 32#usize } state3 out

/-- [moulin_majority_full::hash::hash_encoded]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.hash_encoded
  («name» : Str) (encoded : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← hash.Sponge.new 72#usize
  let v ← hash.label «name»
  let s := alloc.vec.Vec.deref v
  let sponge1 ← hash.Sponge.string sponge s
  let sponge2 ← hash.Sponge.absorb sponge1 encoded
  let s1 ← hash.Sponge.finish sponge2 6#u8
  let (a, _) ← hash.Stream.bytes 64#usize s1
  ok a

/-- [moulin_majority_full::hash::cshake]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.cshake
  («name» : Str) (parts : Slice (Slice Std.U8)) : Result hash.Sponge := do
  let sponge ← hash.Sponge.new 136#usize
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← hash.label «name»
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let sponge1 ← hash.Sponge.block sponge s2
  hash.Sponge.strings sponge1 parts 0#usize

/-- [moulin_majority_full::hash::g]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.g
  («name» : Str) (parts : Slice (Slice Std.U8)) : Result hash.Stream := do
  let s ← hash.cshake «name» parts
  hash.Sponge.finish s 4#u8

/-- [moulin_majority_full::hash::kmac]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.kmac
  (key1 : Slice Std.U8) («name» : Str) (parts : Slice (Slice Std.U8)) :
  Result hash.Sponge
  := do
  let sponge ← hash.Sponge.new 136#usize
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ 75#u8, 77#u8, 65#u8, 67#u8 ]))
  let v ← hash.label «name»
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let sponge1 ← hash.Sponge.block sponge s2
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ key1 ]))
  let sponge2 ← hash.Sponge.block sponge1 s3
  let sponge3 ← hash.Sponge.strings sponge2 parts 0#usize
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, 1#u8 ]))
  hash.Sponge.absorb sponge3 s4

/-- [moulin_majority_full::hash::cshake_under]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.cshake_under
  (key1 : Slice Std.U8) («name» : Str) (parts : Slice (Slice Std.U8)) :
  Result hash.Sponge
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ key1 ]))
  let sponge ← hash.cshake «name» s
  hash.Sponge.strings sponge parts 0#usize

/-- [moulin_majority_full::hash::keyed]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.keyed
  (mac : Bool) (key1 : Slice Std.U8) («name» : Str)
  (parts : Slice (Slice Std.U8)) :
  Result hash.Stream
  := do
  if mac
  then let s ← hash.kmac key1 «name» parts
       hash.Sponge.finish s 4#u8
  else let s ← hash.cshake_under key1 «name» parts
       hash.Sponge.finish s 4#u8

/-- [moulin_majority_full::hash::under]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.under
  (mac : Bool) (key1 : Slice Std.U8) («name» : Str)
  (parts : Slice (Slice Std.U8)) :
  Result hash.Stream
  := do
  hash.keyed mac key1 «name» parts

/-- [moulin_majority_full::hash::prf]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.prf
  (key1 : Slice Std.U8) («name» : Str) (parts : Slice (Slice Std.U8)) :
  Result hash.Stream
  := do
  hash.under true key1 «name» parts

/-- [moulin_majority_full::hash::g_under]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.g_under
  (key1 : Slice Std.U8) («name» : Str) (parts : Slice (Slice Std.U8)) :
  Result hash.Stream
  := do
  hash.under false key1 «name» parts

/-- [moulin_majority_full::hash::shake]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.shake
  (rate : Std.Usize) (parts : Slice (Slice Std.U8)) : Result hash.Stream := do
  let sponge ← hash.Sponge.new rate
  let sponge1 ← hash.Sponge.absorb_all sponge parts 0#usize
  hash.Sponge.finish sponge1 31#u8

/-- [moulin_majority_full::hash::idle]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.idle : Result hash.Stream := do
  let s ← lift (Array.to_slice (Std.Array.empty (Slice Std.U8)))
  hash.shake 136#usize s

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::join]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.Four.join_loop0.body
  (streams : Slice hash.Stream) (start : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (room : secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.U64))) (secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some lane =>
    let s ← Slice.index_usize streams lane
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) room
    let i ← start + 100#usize
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start, «end» := i }
    let s2 ← hash.Sponge.lay s.sponge s1 lane
    let v1 := index_mut_back s2
    let room1 := deref_mut_back v1
    ok (cont (iter1, room1))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::join]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.Four.join_loop0
  (iter : core.ops.range.Range Std.Usize) (streams : Slice hash.Stream)
  (room : secret.Secret (alloc.vec.Vec Std.U64)) (start : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, room1) => hash.Four.join_loop0.body streams start iter1 room1)
    (iter, room)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::join]: loop body 1:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.Four.join_loop1.body
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (room : secret.Secret (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec Std.U64))) (secret.Secret (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some lane =>
    let s ← hash.idle
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) room
    let i ← start + 100#usize
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v { start, «end» := i }
    let s2 ← hash.Sponge.lay s.sponge s1 lane
    let v1 := index_mut_back s2
    let room1 := deref_mut_back v1
    ok (cont (iter1, room1))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::join]: loop 1:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.Four.join_loop1
  (iter : core.ops.range.Range Std.Usize)
  (room : secret.Secret (alloc.vec.Vec Std.U64)) (start : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, room1) => hash.Four.join_loop1.body start iter1 room1)
    (iter, room)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::join]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Four.join (streams : Slice hash.Stream) : Result hash.Four := do
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 203#usize
  let room ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) room
  let s := alloc.vec.Vec.deref v1
  let start ← hash.aligned s
  let i := Slice.len streams
  let room1 ←
    hash.Four.join_loop0 { start := 0#usize, «end» := i } streams room start
  let i1 := Slice.len streams
  let room2 ←
    hash.Four.join_loop1 { start := i1, «end» := 4#usize } room1 start
  ok { room := room2, start, «at» := 17#usize }

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::permute]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Four.permute (self : hash.Four) : Result hash.Four := do
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self.room
  let i ← self.start + 200#usize
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) v { start := self.start, «end» := i }
  let ((state, between), split_at_mut_back) ←
    core.slice.Slice.split_at_mut s 100#usize
  let (state1, between1) ← hash.permute 4#usize state between
  let s1 := split_at_mut_back (state1, between1)
  let v1 := index_mut_back s1
  let s2 := deref_mut_back v1
  ok { self with room := s2, «at» := 0#usize }

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::part]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.Four.part
  (self : hash.Four) (out : Slice Std.U64) (done1 : Std.Usize) :
  Result (Std.Usize × hash.Four × (Slice Std.U64))
  := do
  let self1 ← if self.at = 17#usize
              then hash.Four.permute self
              else ok self
  let i := Slice.len out
  let i1 ← i / 4#usize
  let wanted ← i1 - done1
  let left ← 17#usize - self1.at
  let i2 ← 4#usize * self1.at
  let «from» ← self1.start + i2
  let count ← if wanted < left
              then ok wanted
              else ok left
  let i3 ← 4#usize * done1
  let i4 ← done1 + count
  let i5 ← 4#usize * i4
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
      { start := i3, «end» := i5 }
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U64.Insts.ZeroizeDefaultIsZeroes) self1.room
  let i6 ← 4#usize * count
  let i7 ← «from» + i6
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) v
      { start := «from», «end» := i7 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  let i8 ← self1.at + count
  let out1 := index_mut_back s2
  ok (count, { self1 with «at» := i8 }, out1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::words]: loop body 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full_hash.hash.Four.words_loop.body
  (self : hash.Four) (out : Slice Std.U64) (done1 : Std.Usize) :
  Result (ControlFlow (hash.Four × (Slice Std.U64) × Std.Usize) (hash.Four ×
    (Slice Std.U64)))
  := do
  let i := Slice.len out
  let i1 ← i / 4#usize
  if done1 < i1
  then
    let (i2, self1, out1) ← hash.Four.part self out done1
    let done2 ← done1 + i2
    ok (cont (self1, out1, done2))
  else ok (done (self, out))

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::words]: loop 0:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[rust_loop]
def _root_.moulin_majority_full_hash.hash.Four.words_loop
  (self : hash.Four) (out : Slice Std.U64) (done1 : Std.Usize) :
  Result (hash.Four × (Slice Std.U64))
  := do
  loop
    (fun (self1, out1, done2) => hash.Four.words_loop.body self1 out1 done2)
    (self, out, done1)

/-- [moulin_majority_full::hash::{moulin_majority_full::hash::Four}::words]:
    Source: 'moulin/majority-full/src/hash.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.hash.Four.words
  (self : hash.Four) (out : Slice Std.U64) :
  Result (hash.Four × (Slice Std.U64))
  := do
  hash.Four.words_loop self out 0#usize

/-- [moulin_majority_full::hash::seeded]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.seeded
  (new : Slice Std.U8) (hedge : Slice Std.U8) (calls : Std.U64) :
  Result hash.Stream
  := do
  let a ← lift (core.num.U64.to_le_bytes calls)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ new, hedge, s ]))
  let s2 ← hash.cshake (Rust.toStr "source") s1
  hash.Sponge.finish s2 4#u8

/-- [moulin_majority_full::hash::counts]:
    Source: 'moulin/majority-full/src/hash.rs' -/
def _root_.moulin_majority_full_hash.hash.counts
  (unused : Std.U64) (purpose : Std.U64) : Result (Std.U64 × Std.U64) := do
  let i ← lift (core.num.U64.wrapping_sub purpose unused)
  let i1 ← i % 4#u64
  let count ← lift (core.num.U64.wrapping_add unused i1)
  let i2 ← lift (core.num.U64.wrapping_add count 1#u64)
  ok (count, i2)

end moulin_majority_full_hash
