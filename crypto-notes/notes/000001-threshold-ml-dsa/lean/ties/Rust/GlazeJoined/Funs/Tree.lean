-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
import Rust.GlazeJoined.Funs.Form
import Rust.GlazeJoined.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::tree::digest]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.digest_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i, «end» := i2 }
    let i3 ← Slice.index_usize words w
    let a ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [glaze_joined::tree::digest]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.digest_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, out1) => tree.digest_loop.body words iter1 out1)
    (iter, out)

/-- [glaze_joined::tree::digest]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.digest (words : Slice Std.U64) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let i := Slice.len words
  tree.digest_loop { start := 0#usize, «end» := i } words out

/-- [glaze_joined::tree::TURNS]
    Source: 'glaze/joined/src/tree.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.tree.TURNS : Array Std.U32 25#usize :=
  Array.make 25#usize [
    0#u32, 1#u32, 62#u32, 28#u32, 27#u32, 36#u32, 44#u32, 6#u32, 55#u32,
    20#u32, 3#u32, 10#u32, 43#u32, 25#u32, 39#u32, 41#u32, 45#u32, 15#u32,
    21#u32, 8#u32, 18#u32, 2#u32, 61#u32, 56#u32, 14#u32
    ]

/-- [glaze_joined::tree::row]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.row
  (a : Array Std.U64 100#usize) (d : Array Std.U64 5#usize)
  (next : Array Std.U64 100#usize) (l : Std.Usize) (y : Std.Usize) :
  Result (Array Std.U64 100#usize)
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
  let i26 ← 4#usize * i25
  let i27 ← i26 + l
  let i28 ← Array.index_usize a i27
  let i29 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 0#usize
  let i30 ← i29 % 5#usize
  let i31 ← Array.index_usize d i30
  let i32 ← lift (i28 ^^^ i31)
  let i33 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 0#usize
  let i34 ← Array.index_usize tree.TURNS i33
  let i35 ← lift (core.num.U64.rotate_left i32 i34)
  let i36 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i37 ← 4#usize * i36
  let i38 ← i37 + l
  let i39 ← Array.index_usize a i38
  let i40 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i41 ← i40 % 5#usize
  let i42 ← Array.index_usize d i41
  let i43 ← lift (i39 ^^^ i42)
  let i44 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i45 ← Array.index_usize tree.TURNS i44
  let i46 ← lift (core.num.U64.rotate_left i43 i45)
  let i47 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i48 ← 4#usize * i47
  let i49 ← i48 + l
  let i50 ← Array.index_usize a i49
  let i51 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i52 ← i51 % 5#usize
  let i53 ← Array.index_usize d i52
  let i54 ← lift (i50 ^^^ i53)
  let i55 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i56 ← Array.index_usize tree.TURNS i55
  let i57 ← lift (core.num.U64.rotate_left i54 i56)
  let i58 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i59 ← 4#usize * i58
  let i60 ← i59 + l
  let i61 ← Array.index_usize a i60
  let i62 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i63 ← i62 % 5#usize
  let i64 ← Array.index_usize d i63
  let i65 ← lift (i61 ^^^ i64)
  let i66 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i67 ← Array.index_usize tree.TURNS i66
  let i68 ← lift (core.num.U64.rotate_left i65 i67)
  let i69 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i70 ← 4#usize * i69
  let i71 ← i70 + l
  let i72 ← Array.index_usize a i71
  let i73 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i74 ← i73 % 5#usize
  let i75 ← Array.index_usize d i74
  let i76 ← lift (i72 ^^^ i75)
  let i77 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i78 ← Array.index_usize tree.TURNS i77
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
  let i91 ← 4#usize * i90
  let i92 ← i91 + l
  let i93 ← lift (i80 ^^^ i88)
  let next1 ← Array.update next i92 i93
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
  let i105 ← 4#usize * i104
  let i106 ← i105 + l
  let i107 ← lift (i94 ^^^ i102)
  let next2 ← Array.update next1 i106 i107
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
  let i119 ← 4#usize * i118
  let i120 ← i119 + l
  let i121 ← lift (i108 ^^^ i116)
  let next3 ← Array.update next2 i120 i121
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
  let i133 ← 4#usize * i132
  let i134 ← i133 + l
  let i135 ← lift (i122 ^^^ i130)
  let next4 ← Array.update next3 i134 i135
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
  let i147 ← 4#usize * i146
  let i148 ← i147 + l
  let i149 ← lift (i136 ^^^ i144)
  Array.update next4 i148 i149

/-- [glaze_joined::tree::round]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.round_loop.body
  (a : Array Std.U64 100#usize) (constant : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (next : Array Std.U64 100#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    100#usize)) (Array Std.U64 100#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some l =>
    let i ← 4#usize * 0#usize
    let i1 ← i + l
    let i2 ← Array.index_usize a i1
    let i3 ← 4#usize * 0#usize
    let i4 ← i3 + 20#usize
    let i5 ← i4 + l
    let i6 ← Array.index_usize a i5
    let i7 ← lift (i2 ^^^ i6)
    let i8 ← 4#usize * 0#usize
    let i9 ← i8 + 40#usize
    let i10 ← i9 + l
    let i11 ← Array.index_usize a i10
    let i12 ← lift (i7 ^^^ i11)
    let i13 ← 4#usize * 0#usize
    let i14 ← i13 + 60#usize
    let i15 ← i14 + l
    let i16 ← Array.index_usize a i15
    let i17 ← lift (i12 ^^^ i16)
    let i18 ← 4#usize * 0#usize
    let i19 ← i18 + 80#usize
    let i20 ← i19 + l
    let i21 ← Array.index_usize a i20
    let i22 ← lift (i17 ^^^ i21)
    let i23 ← 4#usize * 1#usize
    let i24 ← i23 + l
    let i25 ← Array.index_usize a i24
    let i26 ← 4#usize * 1#usize
    let i27 ← i26 + 20#usize
    let i28 ← i27 + l
    let i29 ← Array.index_usize a i28
    let i30 ← lift (i25 ^^^ i29)
    let i31 ← 4#usize * 1#usize
    let i32 ← i31 + 40#usize
    let i33 ← i32 + l
    let i34 ← Array.index_usize a i33
    let i35 ← lift (i30 ^^^ i34)
    let i36 ← 4#usize * 1#usize
    let i37 ← i36 + 60#usize
    let i38 ← i37 + l
    let i39 ← Array.index_usize a i38
    let i40 ← lift (i35 ^^^ i39)
    let i41 ← 4#usize * 1#usize
    let i42 ← i41 + 80#usize
    let i43 ← i42 + l
    let i44 ← Array.index_usize a i43
    let i45 ← lift (i40 ^^^ i44)
    let i46 ← 4#usize * 2#usize
    let i47 ← i46 + l
    let i48 ← Array.index_usize a i47
    let i49 ← 4#usize * 2#usize
    let i50 ← i49 + 20#usize
    let i51 ← i50 + l
    let i52 ← Array.index_usize a i51
    let i53 ← lift (i48 ^^^ i52)
    let i54 ← 4#usize * 2#usize
    let i55 ← i54 + 40#usize
    let i56 ← i55 + l
    let i57 ← Array.index_usize a i56
    let i58 ← lift (i53 ^^^ i57)
    let i59 ← 4#usize * 2#usize
    let i60 ← i59 + 60#usize
    let i61 ← i60 + l
    let i62 ← Array.index_usize a i61
    let i63 ← lift (i58 ^^^ i62)
    let i64 ← 4#usize * 2#usize
    let i65 ← i64 + 80#usize
    let i66 ← i65 + l
    let i67 ← Array.index_usize a i66
    let i68 ← lift (i63 ^^^ i67)
    let i69 ← 4#usize * 3#usize
    let i70 ← i69 + l
    let i71 ← Array.index_usize a i70
    let i72 ← 4#usize * 3#usize
    let i73 ← i72 + 20#usize
    let i74 ← i73 + l
    let i75 ← Array.index_usize a i74
    let i76 ← lift (i71 ^^^ i75)
    let i77 ← 4#usize * 3#usize
    let i78 ← i77 + 40#usize
    let i79 ← i78 + l
    let i80 ← Array.index_usize a i79
    let i81 ← lift (i76 ^^^ i80)
    let i82 ← 4#usize * 3#usize
    let i83 ← i82 + 60#usize
    let i84 ← i83 + l
    let i85 ← Array.index_usize a i84
    let i86 ← lift (i81 ^^^ i85)
    let i87 ← 4#usize * 3#usize
    let i88 ← i87 + 80#usize
    let i89 ← i88 + l
    let i90 ← Array.index_usize a i89
    let i91 ← lift (i86 ^^^ i90)
    let i92 ← 4#usize * 4#usize
    let i93 ← i92 + l
    let i94 ← Array.index_usize a i93
    let i95 ← 4#usize * 4#usize
    let i96 ← i95 + 20#usize
    let i97 ← i96 + l
    let i98 ← Array.index_usize a i97
    let i99 ← lift (i94 ^^^ i98)
    let i100 ← 4#usize * 4#usize
    let i101 ← i100 + 40#usize
    let i102 ← i101 + l
    let i103 ← Array.index_usize a i102
    let i104 ← lift (i99 ^^^ i103)
    let i105 ← 4#usize * 4#usize
    let i106 ← i105 + 60#usize
    let i107 ← i106 + l
    let i108 ← Array.index_usize a i107
    let i109 ← lift (i104 ^^^ i108)
    let i110 ← 4#usize * 4#usize
    let i111 ← i110 + 80#usize
    let i112 ← i111 + l
    let i113 ← Array.index_usize a i112
    let i114 ← lift (i109 ^^^ i113)
    let i115 ← 0#usize + 4#usize
    let i116 ← i115 % 5#usize
    let i117 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i116
    let i118 ← 0#usize + 1#usize
    let i119 ← i118 % 5#usize
    let i120 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i119
    let i121 ← lift (core.num.U64.rotate_left i120 1#u32)
    let i122 ← lift (i117 ^^^ i121)
    let i123 ← 1#usize + 4#usize
    let i124 ← i123 % 5#usize
    let i125 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i124
    let i126 ← 1#usize + 1#usize
    let i127 ← i126 % 5#usize
    let i128 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i127
    let i129 ← lift (core.num.U64.rotate_left i128 1#u32)
    let i130 ← lift (i125 ^^^ i129)
    let i131 ← 2#usize + 4#usize
    let i132 ← i131 % 5#usize
    let i133 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i132
    let i134 ← 2#usize + 1#usize
    let i135 ← i134 % 5#usize
    let i136 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i135
    let i137 ← lift (core.num.U64.rotate_left i136 1#u32)
    let i138 ← lift (i133 ^^^ i137)
    let i139 ← 3#usize + 4#usize
    let i140 ← i139 % 5#usize
    let i141 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i140
    let i142 ← 3#usize + 1#usize
    let i143 ← i142 % 5#usize
    let i144 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i143
    let i145 ← lift (core.num.U64.rotate_left i144 1#u32)
    let i146 ← lift (i141 ^^^ i145)
    let i147 ← 4#usize + 4#usize
    let i148 ← i147 % 5#usize
    let i149 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i148
    let i150 ← 4#usize + 1#usize
    let i151 ← i150 % 5#usize
    let i152 ←
      Array.index_usize (Array.make 5#usize [ i22, i45, i68, i91, i114 ]) i151
    let i153 ← lift (core.num.U64.rotate_left i152 1#u32)
    let i154 ← lift (i149 ^^^ i153)
    let next1 ←
      tree.row a (Array.make 5#usize [ i122, i130, i138, i146, i154 ]) next l
        0#usize
    let next2 ←
      tree.row a (Array.make 5#usize [ i122, i130, i138, i146, i154 ]) next1 l
        1#usize
    let next3 ←
      tree.row a (Array.make 5#usize [ i122, i130, i138, i146, i154 ]) next2 l
        2#usize
    let next4 ←
      tree.row a (Array.make 5#usize [ i122, i130, i138, i146, i154 ]) next3 l
        3#usize
    let next5 ←
      tree.row a (Array.make 5#usize [ i122, i130, i138, i146, i154 ]) next4 l
        4#usize
    let i155 ← Array.index_usize next5 l
    let i156 ← lift (i155 ^^^ constant)
    let a1 ← Array.update next5 l i156
    ok (cont (iter1, a1))

/-- [glaze_joined::tree::round]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.round_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 100#usize)
  (next : Array Std.U64 100#usize) (constant : Std.U64) :
  Result (Array Std.U64 100#usize)
  := do
  loop
    (fun (iter1, next1) => tree.round_loop.body a constant iter1 next1)
    (iter, next)

/-- [glaze_joined::tree::round]:
    Source: 'glaze/joined/src/tree.rs' -/
@[reducible]
def _root_.glaze_joined.tree.round
  (a : Array Std.U64 100#usize) (next : Array Std.U64 100#usize)
  (constant : Std.U64) :
  Result (Array Std.U64 100#usize)
  := do
  tree.round_loop { start := 0#usize, «end» := 4#usize } a next constant

/-- [glaze_joined::tree::CONSTANTS]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.CONSTANTS_loop.body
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

/-- [glaze_joined::tree::CONSTANTS]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.CONSTANTS_loop
  (constants : Array Std.U64 24#usize) (register : Std.U8) (i : Std.Usize) :
  Result (Array Std.U64 24#usize)
  := do
  loop
    (fun (constants1, register1, i1) => tree.CONSTANTS_loop.body constants1
      register1 i1)
    (constants, register, i)

/-- [glaze_joined::tree::CONSTANTS]
    Source: 'glaze/joined/src/tree.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.tree.CONSTANTS : Result (Array Std.U64 24#usize) :=
  let constants := Array.repeat 24#usize 0#u64
  tree.CONSTANTS_loop constants 1#u8 0#usize

/-- [glaze_joined::tree::permute]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.permute_loop.body
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 100#usize)
  (between : Array Std.U64 100#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    100#usize) × (Array Std.U64 100#usize)) ((Array Std.U64 100#usize) × (Array
    Std.U64 100#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, between))
  | some i =>
    let a1 ← tree.CONSTANTS
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize a1 i1
    let between1 ← tree.round a between i2
    let a2 ← tree.CONSTANTS
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize a2 i4
    let a3 ← tree.round between1 a i5
    ok (cont (iter1, a3, between1))

/-- [glaze_joined::tree::permute]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.permute_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 100#usize)
  (between : Array Std.U64 100#usize) :
  Result ((Array Std.U64 100#usize) × (Array Std.U64 100#usize))
  := do
  loop
    (fun (iter1, a1, between1) => tree.permute_loop.body iter1 a1 between1)
    (iter, a, between)

/-- [glaze_joined::tree::permute]:
    Source: 'glaze/joined/src/tree.rs' -/
@[reducible]
def _root_.glaze_joined.tree.permute
  (a : Array Std.U64 100#usize) (between : Array Std.U64 100#usize) :
  Result ((Array Std.U64 100#usize) × (Array Std.U64 100#usize))
  := do
  tree.permute_loop { start := 0#usize, «end» := 12#usize } a between

/-- [glaze_joined::tree::RATE]
    Source: 'glaze/joined/src/tree.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.tree.RATE : Std.Usize := 17#usize

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop body 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.Sponges.hash_loop0_loop0.body
  (start : Array Std.U64 25#usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sponges)
    tree.Sponges)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ← Array.index_usize start w
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.state
    let i1 ← 4#usize * w
    let i2 ← i1 + l
    let a1 ← Array.update a i2 i
    let z := deref_mut_back a1
    ok (cont (iter1, { self with state := z }))

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.Sponges.hash_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges)
  (start : Array Std.U64 25#usize) (w : Std.Usize) :
  Result tree.Sponges
  := do
  loop
    (fun (iter1, self1) => tree.Sponges.hash_loop0_loop0.body start w iter1
      self1)
    (iter, self)

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.Sponges.hash_loop0.body
  (start : Array Std.U64 25#usize) (iter : core.ops.range.Range Std.Usize)
  (self : tree.Sponges) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sponges)
    tree.Sponges)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let self1 ←
      tree.Sponges.hash_loop0_loop0 { start := 0#usize, «end» := 4#usize } self
        start w
    ok (cont (iter1, self1))

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.Sponges.hash_loop0
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges)
  (start : Array Std.U64 25#usize) :
  Result tree.Sponges
  := do
  loop
    (fun (iter1, self1) => tree.Sponges.hash_loop0.body start iter1 self1)
    (iter, self)

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop body 3:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.Sponges.hash_loop1_loop0.body
  (input : Slice Std.U64) (len : Std.Usize) («at» : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sponges)
    tree.Sponges)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i1 ← l * len
    let i2 ← i1 + i
    let i3 ← Slice.index_usize input i2
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.state
    let i4 ← 4#usize * «at»
    let i5 ← i4 + l
    let i6 ← Array.index_usize a i5
    let i7 ← lift (i6 ^^^ i3)
    let a1 ← Array.update a i5 i7
    let z := deref_mut_back a1
    ok (cont (iter1, { self with state := z }))

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop 3:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.Sponges.hash_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges)
  (input : Slice Std.U64) (len : Std.Usize) («at» : Std.Usize) (i : Std.Usize)
  :
  Result tree.Sponges
  := do
  loop
    (fun (iter1, self1) => tree.Sponges.hash_loop1_loop0.body input len «at» i
      iter1 self1)
    (iter, self)

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop body 2:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.Sponges.hash_loop1.body
  (input : Slice Std.U64) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sponges ×
    Std.Usize) (tree.Sponges × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at»))
  | some i =>
    let self1 ←
      tree.Sponges.hash_loop1_loop0 { start := 0#usize, «end» := 4#usize } self
        input len «at» i
    let at1 ← «at» + 1#usize
    if at1 = tree.RATE
    then
      let (a, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) self1.state
      let (a1, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) self1.between
      let (a2, a3) ← tree.permute a a1
      let z := deref_mut_back1 a3
      let z1 := deref_mut_back a2
      ok (cont (iter1, { self1 with state := z1, between := z }, 0#usize))
    else ok (cont (iter1, self1, at1))

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop 2:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.Sponges.hash_loop1
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges)
  (input : Slice Std.U64) (len : Std.Usize) («at» : Std.Usize) :
  Result (tree.Sponges × Std.Usize)
  := do
  loop
    (fun (iter1, self1, at1) => tree.Sponges.hash_loop1.body input len iter1
      self1 at1)
    (iter, self, «at»)

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop body 4:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.Sponges.hash_loop2.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : tree.Sponges) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sponges)
    tree.Sponges)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.state
    let i ← 4#usize * «at»
    let i1 ← i + l
    let i2 ← Array.index_usize a i1
    let i3 ← lift (i2 ^^^ 4#u64)
    let a1 ← Array.update a i1 i3
    let i4 ← 128#u64 <<< 56#i32
    let z := deref_mut_back a1
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i5 ← tree.RATE - 1#usize
    let i6 ← 4#usize * i5
    let i7 ← i6 + l
    let i8 ← Array.index_usize a2 i7
    let i9 ← lift (i8 ^^^ i4)
    let a3 ← Array.update a2 i7 i9
    let z1 := deref_mut_back1 a3
    ok (cont (iter1, { self with state := z1 }))

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop 4:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.Sponges.hash_loop2
  (iter : core.ops.range.Range Std.Usize) (self : tree.Sponges)
  («at» : Std.Usize) :
  Result tree.Sponges
  := do
  loop
    (fun (iter1, self1) => tree.Sponges.hash_loop2.body «at» iter1 self1)
    (iter, self)

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop body 6:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.Sponges.hash_loop3_loop0.body
  (z : zeroize.Zeroizing (Array Std.U64 100#usize)) (i : Std.Usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← 4#usize * w
    let i2 ← i1 + l
    let i3 ← Array.index_usize a i2
    let i4 ← l * i
    let i5 ← i4 + w
    let s ← Slice.update out i5 i3
    ok (cont (iter1, s))

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop 6:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.Sponges.hash_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (Array Std.U64 100#usize)) (i : Std.Usize)
  (out : Slice Std.U64) (l : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => tree.Sponges.hash_loop3_loop0.body z i l iter1 out1)
    (iter, out)

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop body 5:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.Sponges.hash_loop3.body
  (z : zeroize.Zeroizing (Array Std.U64 100#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      tree.Sponges.hash_loop3_loop0 { start := 0#usize, «end» := i } z i out l
    ok (cont (iter1, out1))

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]: loop 5:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.Sponges.hash_loop3
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (Array Std.U64 100#usize)) (i : Std.Usize)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => tree.Sponges.hash_loop3.body z i iter1 out1)
    (iter, out)

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::hash]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.Sponges.hash
  (self : tree.Sponges) (start : Array Std.U64 25#usize)
  (input : Slice Std.U64) (len : Std.Usize) (out : Slice Std.U64) :
  Result (tree.Sponges × (Slice Std.U64))
  := do
  let self1 ←
    tree.Sponges.hash_loop0 { start := 0#usize, «end» := 25#usize } self start
  let (self2, «at») ←
    tree.Sponges.hash_loop1 { start := 0#usize, «end» := len } self1 input len
      0#usize
  let self3 ←
    tree.Sponges.hash_loop2 { start := 0#usize, «end» := 4#usize } self2 «at»
  let (a, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self3.state
  let (a1, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 100#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self3.between
  let (a2, a3) ← tree.permute a a1
  let z := deref_mut_back1 a3
  let z1 := deref_mut_back a2
  let out1 ←
    tree.Sponges.hash_loop3 { start := 0#usize, «end» := 4#usize } z1
      self3.words out
  ok ({ self3 with state := z1, between := z }, out1)

/-- [glaze_joined::tree::COSET]
    Source: 'glaze/joined/src/tree.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.tree.COSET : Std.Usize := 64#usize

/-- [glaze_joined::tree::climb]: loop body 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.climb_loop0_loop0.body
  (node : Array Std.U64 25#usize) (level : Array Std.U64 512#usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (four : tree.Sponges) (up : Array Std.U64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sponges × (Array
    Std.U64 512#usize)) (tree.Sponges × (Array Std.U64 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, up))
  | some g =>
    let i ← 8#usize * g
    let i1 ← i * size
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) level
        { start := i1 }
    let i2 ← 2#usize * size
    let i3 ← 4#usize * g
    let i4 ← i3 * size
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) up
        { start := i4 }
    let (four1, s2) ← tree.Sponges.hash four node s i2 s1
    let up1 := index_mut_back s2
    ok (cont (iter1, four1, up1))

/-- [glaze_joined::tree::climb]: loop 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.climb_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (four : tree.Sponges)
  (node : Array Std.U64 25#usize) (level : Array Std.U64 512#usize)
  (up : Array Std.U64 512#usize) (size : Std.Usize) :
  Result (tree.Sponges × (Array Std.U64 512#usize))
  := do
  loop
    (fun (iter1, four1, up1) => tree.climb_loop0_loop0.body node level size
      iter1 four1 up1)
    (iter, four, up)

/-- [glaze_joined::tree::climb]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.climb_loop0.body
  (node : Array Std.U64 25#usize) (size : Std.Usize) (four : tree.Sponges)
  (level : Array Std.U64 512#usize) (up : Array Std.U64 512#usize)
  (count : Std.Usize) :
  Result (ControlFlow (tree.Sponges × (Array Std.U64 512#usize) × (Array
    Std.U64 512#usize) × Std.Usize) (tree.Sponges × (Array Std.U64 512#usize) ×
    (Array Std.U64 512#usize)))
  := do
  if count >= 2#usize
  then
    let i ← core.num.Usize.div_ceil count 4#usize
    let (four1, up1) ←
      tree.climb_loop0_loop0 { start := 0#usize, «end» := i } four node level
        up size
    let count1 ← count / 2#usize
    ok (cont (four1, up1, up1, count1))
  else ok (done (four, level, up))

/-- [glaze_joined::tree::climb]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.climb_loop0
  (four : tree.Sponges) (node : Array Std.U64 25#usize)
  (level : Array Std.U64 512#usize) (up : Array Std.U64 512#usize)
  (size : Std.Usize) (count : Std.Usize) :
  Result (tree.Sponges × (Array Std.U64 512#usize) × (Array Std.U64 512#usize))
  := do
  loop
    (fun (four1, level1, up1, count1) => tree.climb_loop0.body node size four1
      level1 up1 count1)
    (four, level, up, count)

/-- [glaze_joined::tree::climb]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.climb
  (four : tree.Sponges) (node : Array Std.U64 25#usize)
  (level : Array Std.U64 512#usize) (up : Array Std.U64 512#usize)
  (size : Std.Usize) :
  Result (tree.Sponges × (Array Std.U64 512#usize) × (Array Std.U64 512#usize))
  := do
  let count ← tree.COSET / 2#usize
  tree.climb_loop0 four node level up size count

/-- [glaze_joined::tree::plant]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.plant_loop.body
  (leaf : Array Std.U64 25#usize) (words : Slice Std.U64) (len : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (four : tree.Sponges) (level : Array Std.U64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Sponges × (Array
    Std.U64 512#usize)) (tree.Sponges × (Array Std.U64 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, level))
  | some g =>
    let i ← 4#usize * g
    let i1 ← i * len
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) words
        { start := i1 }
    let i2 ← 4#usize * g
    let i3 ← i2 * size
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) level
        { start := i3 }
    let (four1, s2) ← tree.Sponges.hash four leaf s len s1
    let level1 := index_mut_back s2
    ok (cont (iter1, four1, level1))

/-- [glaze_joined::tree::plant]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.plant_loop
  (iter : core.ops.range.Range Std.Usize) (four : tree.Sponges)
  (leaf : Array Std.U64 25#usize) (words : Slice Std.U64) (len : Std.Usize)
  (level : Array Std.U64 512#usize) (size : Std.Usize) :
  Result (tree.Sponges × (Array Std.U64 512#usize))
  := do
  loop
    (fun (iter1, four1, level1) => tree.plant_loop.body leaf words len size
      iter1 four1 level1)
    (iter, four, level)

/-- [glaze_joined::tree::plant]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.plant
  (four : tree.Sponges) (leaf : Array Std.U64 25#usize) (words : Slice Std.U64)
  (len : Std.Usize) (level : Array Std.U64 512#usize) (size : Std.Usize) :
  Result (tree.Sponges × (Array Std.U64 512#usize))
  := do
  let i ← tree.COSET / 4#usize
  tree.plant_loop { start := 0#usize, «end» := i } four leaf words len level
    size

/-- [glaze_joined::tree::lay]: loop body 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.lay_loop0_loop0.body
  (x : Slice glaze_proof.field.Fp) (width : Std.Usize) (r : Std.Usize)
  (place1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← r * width
    let i2 ← i1 + i
    let f ← Slice.index_usize x i2
    let i3 ← glaze_proof.field.Fp.to_u64 f
    let i4 ← width + 1#usize
    let i5 ← place1 * i4
    let i6 ← i5 + 1#usize
    let i7 ← i6 + i
    let s ← Slice.update words i7 i3
    ok (cont (iter1, s))

/-- [glaze_joined::tree::lay]: loop 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.lay_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (x : Slice glaze_proof.field.Fp) (width : Std.Usize) (r : Std.Usize)
  (place1 : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => tree.lay_loop0_loop0.body x width r place1 iter1
      words1)
    (iter, words)

/-- [glaze_joined::tree::lay]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.lay_loop0.body
  (x : Slice glaze_proof.field.Fp) (width : Std.Usize) (j : Std.Usize)
  (cosets : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some r =>
    let i ← lift (UScalar.cast .U8 r)
    let i1 ← core.num.U8.reverse_bits i
    let i2 ← lift (UScalar.cast .Usize i1)
    let e ← i2 >>> 2#i32
    let i3 ← tree.COSET / 2#usize
    let i4 ← e % 2#usize
    let i5 ← i3 * i4
    let i6 ← e / 2#usize
    let place1 ← i5 + i6
    let i7 ← e % 2#usize
    let i8 ← cosets * i7
    let i9 ← j + i8
    let i10 ← i9 * tree.COSET
    let i11 ← i10 / 2#usize
    let i12 ← e / 2#usize
    let position ← i11 + i12
    let i13 ← lift (UScalar.cast .U64 position)
    let i14 ← width + 1#usize
    let i15 ← place1 * i14
    let i16 ← i13 <<< 32#i32
    let s ← Slice.update words i15 i16
    let words1 ←
      tree.lay_loop0_loop0 { start := 0#usize, «end» := width } s x width r
        place1
    ok (cont (iter1, words1))

/-- [glaze_joined::tree::lay]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.lay_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (x : Slice glaze_proof.field.Fp) (width : Std.Usize) (j : Std.Usize)
  (cosets : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => tree.lay_loop0.body x width j cosets iter1 words1)
    (iter, words)

/-- [glaze_joined::tree::lay]:
    Source: 'glaze/joined/src/tree.rs' -/
@[reducible]
def _root_.glaze_joined.tree.lay
  (words : Slice Std.U64) (x : Slice glaze_proof.field.Fp) (width : Std.Usize)
  (j : Std.Usize) (cosets : Std.Usize) :
  Result (Slice Std.U64)
  := do
  tree.lay_loop0 { start := 0#usize, «end» := tree.COSET } words x width j
    cosets

/-- [glaze_joined::tree::fold]: loop body 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.fold_loop0_loop0.body
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (width : Std.Usize)
  (power : glaze_proof.field.Fp) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ← Slice.index_usize polys i
    let i1 := alloc.vec.Vec.len v
    let f ←
      if e < i1
      then
        do
        let v1 ← Slice.index_usize polys i
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) v1 e
        glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 power
      else ok glaze_proof.field.Fp.ZERO
    let i2 ← e * width
    let i3 ← i2 + i
    let s ← Slice.update x i3 f
    ok (cont (iter1, s))

/-- [glaze_joined::tree::fold]: loop 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.fold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (width : Std.Usize)
  (power : glaze_proof.field.Fp) (e : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, x1) => tree.fold_loop0_loop0.body polys width power e iter1
      x1)
    (iter, x)

/-- [glaze_joined::tree::fold]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.fold_loop0.body
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (shift : glaze_proof.field.Fp) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (power : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp) × glaze_proof.field.Fp) ((Slice glaze_proof.field.Fp)
    × glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, power))
  | some e =>
    let x1 ←
      tree.fold_loop0_loop0 { start := 0#usize, «end» := width } x polys width
        power e
    let power1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign power shift
    ok (cont (iter1, x1, power1))

/-- [glaze_joined::tree::fold]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.fold_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (shift : glaze_proof.field.Fp) (width : Std.Usize)
  (power : glaze_proof.field.Fp) :
  Result ((Slice glaze_proof.field.Fp) × glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, x1, power1) => tree.fold_loop0.body polys shift width iter1 x1
      power1)
    (iter, x, power)

/-- [glaze_joined::tree::fold]: loop body 3:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.fold_loop1_loop0.body
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (width : Std.Usize)
  (power : glaze_proof.field.Fp) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← e % tree.COSET
    let i2 ← i1 * width
    let i3 ← i2 + i
    let (f, index_mut_back) ← Slice.index_mut_usize x i3
    let v ← Slice.index_usize polys i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v e
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 power
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let s := index_mut_back f3
    ok (cont (iter1, s))

/-- [glaze_joined::tree::fold]: loop 3:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.fold_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (width : Std.Usize)
  (power : glaze_proof.field.Fp) (e : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, x1) => tree.fold_loop1_loop0.body polys width power e iter1
      x1)
    (iter, x)

/-- [glaze_joined::tree::fold]: loop body 2:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.fold_loop1.body
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (shift : glaze_proof.field.Fp) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (power : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp) × glaze_proof.field.Fp) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some e =>
    let x1 ←
      tree.fold_loop1_loop0 { start := 0#usize, «end» := width } x polys width
        power e
    let power1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign power shift
    ok (cont (iter1, x1, power1))

/-- [glaze_joined::tree::fold]: loop 2:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.fold_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (shift : glaze_proof.field.Fp) (width : Std.Usize)
  (power : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, x1, power1) => tree.fold_loop1.body polys shift width iter1 x1
      power1)
    (iter, x, power)

/-- [glaze_joined::tree::fold]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.fold
  (x : Slice glaze_proof.field.Fp)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (shift : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let width := Slice.len polys
  let (x1, power) ←
    tree.fold_loop0 { start := 0#usize, «end» := tree.COSET } x polys shift
      width glaze_proof.field.Fp.ONE
  tree.fold_loop1 { start := tree.COSET, «end» := len } x1 polys shift width
    power

/-- [glaze_joined::tree::butterflies]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.butterflies_loop.body
  (w : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (low : Slice glaze_proof.field.Fp) (high : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp) × (Slice glaze_proof.field.Fp)) ((Slice
    glaze_proof.field.Fp) × (Slice glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let u ← Slice.index_usize low i
    let v ← Slice.index_usize high i
    let f ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add u v
    let s ← Slice.update low i f
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub u v
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 w
    let s1 ← Slice.update high i f2
    ok (cont (iter1, s, s1))

/-- [glaze_joined::tree::butterflies]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.butterflies_loop
  (iter : core.ops.range.Range Std.Usize) (w : glaze_proof.field.Fp)
  (low : Slice glaze_proof.field.Fp) (high : Slice glaze_proof.field.Fp) :
  Result ((Slice glaze_proof.field.Fp) × (Slice glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, low1, high1) => tree.butterflies_loop.body w iter1 low1 high1)
    (iter, low, high)

/-- [glaze_joined::tree::butterflies]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.butterflies
  (x : Slice glaze_proof.field.Fp) (apart : Std.Usize) (width : Std.Usize)
  (w : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let ((low, high), split_at_mut_back) ← core.slice.Slice.split_at_mut x apart
  let (low1, high1) ←
    tree.butterflies_loop { start := 0#usize, «end» := width } w low high
  ok (split_at_mut_back (low1, high1))

/-- [glaze_joined::tree::transform]: loop body 2:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.transform_loop0_loop0_loop0.body
  (width : Std.Usize) (powers : Slice glaze_proof.field.Fp) (half : Std.Usize)
  (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← tree.COSET / 2#usize
    let i1 ← i / half
    let i2 ← k * i1
    let w ← Slice.index_usize powers i2
    let i3 ← 2#usize * half
    let i4 ← i3 * part
    let i5 ← i4 + k
    let i6 ← i5 * width
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_proof.field.Fp) x
        { start := i6 }
    let i7 ← half * width
    let s1 ← tree.butterflies s i7 width w
    let x1 := index_mut_back s1
    ok (cont (iter1, x1))

/-- [glaze_joined::tree::transform]: loop 2:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.transform_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (width : Std.Usize) (powers : Slice glaze_proof.field.Fp) (half : Std.Usize)
  (part : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, x1) => tree.transform_loop0_loop0_loop0.body width powers half
      part iter1 x1)
    (iter, x)

/-- [glaze_joined::tree::transform]: loop body 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.transform_loop0_loop0.body
  (width : Std.Usize) (powers : Slice glaze_proof.field.Fp) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some part =>
    let x1 ←
      tree.transform_loop0_loop0_loop0 { start := 0#usize, «end» := half } x
        width powers half part
    ok (cont (iter1, x1))

/-- [glaze_joined::tree::transform]: loop 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.transform_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice glaze_proof.field.Fp)
  (width : Std.Usize) (powers : Slice glaze_proof.field.Fp) (half : Std.Usize)
  :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, x1) => tree.transform_loop0_loop0.body width powers half iter1
      x1)
    (iter, x)

/-- [glaze_joined::tree::transform]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.transform_loop0.body
  (width : Std.Usize) (powers : Slice glaze_proof.field.Fp)
  (x : Slice glaze_proof.field.Fp) (half : Std.Usize) :
  Result (ControlFlow ((Slice glaze_proof.field.Fp) × Std.Usize) (Slice
    glaze_proof.field.Fp))
  := do
  if half >= 1#usize
  then
    let i ← tree.COSET / 2#usize
    let i1 ← i / half
    let x1 ←
      tree.transform_loop0_loop0 { start := 0#usize, «end» := i1 } x width
        powers half
    let half1 ← half / 2#usize
    ok (cont (x1, half1))
  else ok (done x)

/-- [glaze_joined::tree::transform]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.transform_loop0
  (x : Slice glaze_proof.field.Fp) (width : Std.Usize)
  (powers : Slice glaze_proof.field.Fp) (half : Std.Usize) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (x1, half1) => tree.transform_loop0.body width powers x1 half1)
    (x, half)

/-- [glaze_joined::tree::transform]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.transform
  (x : Slice glaze_proof.field.Fp) (width : Std.Usize)
  (powers : Slice glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let half ← tree.COSET / 2#usize
  tree.transform_loop0 x width powers half

/-- [glaze_joined::tree::{glaze_joined::tree::Room}::nodes]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.Room.nodes
  (self : tree.Room) (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (len : Std.Usize) (j : Std.Usize) (cosets : Std.Usize)
  (shift : glaze_proof.field.Fp) :
  Result ((Array (Array Std.U8 64#usize) 2#usize) × tree.Room)
  := do
  let width := Slice.len polys
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.x
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← tree.fold s polys len shift
  let v1 := deref_mut_back1 s1
  let z := deref_mut_back v1
  let (v2, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 := alloc.vec.Vec.deref self.powers
  let s4 ← tree.transform s2 width s3
  let (v3, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.words
  let (s5, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v3)
  let v4 := deref_mut_back3 s4
  let z1 := deref_mut_back2 v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z1
  let s6 := alloc.vec.Vec.deref v5
  let s7 ← tree.lay s5 s6 width j cosets
  let v6 := deref_mut_back5 s7
  let z2 := deref_mut_back4 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z2
  let s8 := alloc.vec.Vec.deref v7
  let i ← width + 1#usize
  let (s9, a) ← tree.plant self.four self.leaf s8 i self.level self.four.words
  let (s10, a1, a2) ← tree.climb s9 self.node a self.up self.four.words
  let s11 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a1
      { «end» := self.four.words }
  let a3 ← tree.digest s11
  let i1 ← 2#usize * self.four.words
  let s12 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) a1
      { start := self.four.words, «end» := i1 }
  let a4 ← tree.digest s12
  ok (Array.make 2#usize [ a3, a4 ],
    { self with four := s10, x := z1, words := z2, level := a1, up := a2 })

/-- [glaze_joined::tree::powers]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.powers_loop.body
  (root : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) (power : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × glaze_proof.field.Fp) (alloc.vec.Vec
    glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out power
    let power1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign power root
    ok (cont (iter1, out1, power1))

/-- [glaze_joined::tree::powers]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.powers_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) (power : glaze_proof.field.Fp)
  (root : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1, power1) => tree.powers_loop.body root iter1 out1 power1)
    (iter, out, power)

/-- [glaze_joined::tree::powers]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.powers : Result (alloc.vec.Vec glaze_proof.field.Fp) := do
  let i ← tree.COSET / 2#usize
  let out := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
  let root ← glaze_proof.field.Fp.root_of_unity tree.COSET
  let i1 ← tree.COSET / 2#usize
  tree.powers_loop { start := 0#usize, «end» := i1 } out
    glaze_proof.field.Fp.ONE root

/-- [glaze_joined::tree::{glaze_joined::tree::Sponges}::new]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.Sponges.new (words : Std.Usize) : Result tree.Sponges := do
  let a := Array.repeat 100#usize 0#u64
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 100#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 := Array.repeat 100#usize 0#u64
  let z1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 100#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a1
  ok { state := z, between := z1, words }

/-- [glaze_joined::tree::add_bytes]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.add_bytes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some i =>
    let i1 ← Slice.index_usize bytes i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let i7 ← Array.index_usize state i6
    let i8 ← lift (i7 ^^^ i5)
    let a ← Array.update state i6 i8
    ok (cont (iter1, a))

/-- [glaze_joined::tree::add_bytes]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.add_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 25#usize)
  (bytes : Slice Std.U8) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => tree.add_bytes_loop.body bytes iter1 state1)
    (iter, state)

/-- [glaze_joined::tree::add_bytes]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.add_bytes
  (state : Array Std.U64 25#usize) (bytes : Slice Std.U8) :
  Result (Array Std.U64 25#usize)
  := do
  let i := Slice.len bytes
  tree.add_bytes_loop { start := 0#usize, «end» := i } state bytes

/-- [glaze_joined::tree::labelled]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.labelled
  (label : Slice Std.U8) : Result (Array Std.U64 25#usize) := do
  let state := Array.repeat 25#usize 0#u64
  let i := Slice.len label
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← 8#u8 * i1
  let y ←
    lift (Std.Array.to_slice
      (Array.make 6#usize [ 1#u8, 136#u8, 1#u8, 0#u8, 1#u8, i2 ] : Array Std.U8
      6#usize))
  let ret := alloc.slice.Slice.into_vec y
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret label
  let s := alloc.vec.Vec.deref ret1
  let state1 ← tree.add_bytes state s
  mldsa.keccak.keccak_p state1 24#usize

/-- [glaze_joined::tree::NODE]
    Source: 'glaze/joined/src/tree.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.tree.NODE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
      110#u8, 101#u8, 100#u8, 47#u8, 116#u8, 114#u8, 101#u8, 101#u8, 45#u8,
      110#u8, 111#u8, 100#u8, 101#u8
      ])

/-- [glaze_joined::tree::node_state]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.node_state : Result (Array Std.U64 25#usize) := do
  tree.labelled tree.NODE

/-- [glaze_joined::tree::name]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.name (context : Slice Std.U8) : Result (Array Std.U8 137#usize) := do
  let out := Array.repeat 137#usize 0#u8
  let i := Slice.len context
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← Array.update out 0#usize i1
  let i2 := Slice.len context
  let i3 ← 1#usize + i2
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out1
      { start := 1#usize, «end» := i3 }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s context
  ok (index_mut_back s1)

/-- [glaze_joined::tree::LEAF]
    Source: 'glaze/joined/src/tree.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.tree.LEAF : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
      110#u8, 101#u8, 100#u8, 47#u8, 116#u8, 114#u8, 101#u8, 101#u8, 45#u8,
      108#u8, 101#u8, 97#u8, 102#u8
      ])

/-- [glaze_joined::tree::leaf_state]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.leaf_state
  (context : Slice Std.U8) : Result (Array Std.U64 25#usize) := do
  let state ← tree.labelled tree.LEAF
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ 2#u8, 4#u8, 72#u8 ] : Array
      Std.U8 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← tree.name context
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let i ← 8#usize * tree.RATE
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      ret1 { «end» := i }
  let state1 ← tree.add_bytes state s1
  let state2 ← mldsa.keccak.keccak_p state1 24#usize
  let i1 ← 8#usize * tree.RATE
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      ret1 { start := i1 }
  tree.add_bytes state2 s2

/-- [glaze_joined::tree::cap]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.cap_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (cosets : Std.Usize)
  (step : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (room : tree.Room) (out : alloc.vec.Vec (Array Std.U8 64#usize))
  (shift : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × tree.Room ×
    (alloc.vec.Vec (Array Std.U8 64#usize)) × glaze_proof.field.Fp)
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i9 ←
      form.Params.test_length
        {
          digest := i,
          width := i1,
          rows := i2,
          layers := i3,
          points := i4,
          combinations := i5,
          log_leaves := i6,
          positions := i7,
          tests := i8,
          work := a
        }
    let (two, room1) ← tree.Room.nodes room polys i9 j cosets shift
    let a1 ← Array.index_usize two 0#usize
    let a2 ← Array.index_usize two 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out j
    let out1 := index_mut_back a1
    let i10 ← j + cosets
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out1 i10
    let shift1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign shift step
    let out2 := index_mut_back1 a2
    ok (cont (iter1, room1, out2, shift1))

/-- [glaze_joined::tree::cap]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.cap_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (cosets : Std.Usize)
  (room : tree.Room) (out : alloc.vec.Vec (Array Std.U8 64#usize))
  (shift : glaze_proof.field.Fp) (step : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, room1, out1, shift1) => tree.cap_loop.body i i1 i2 i3 i4 i5 i6
      i7 i8 a polys cosets step iter1 room1 out1 shift1)
    (iter, room, out, shift)

/-- [glaze_joined::tree::cap]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.cap
  (p : form.Params) (context : Slice Std.U8)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let width := Slice.len polys
  let i ← p.log_leaves - glaze_proof.pcs.CAP
  let i1 ← i - 1#u32
  let cosets ← 1#usize <<< i1
  let i2 ← p.digest / 8#usize
  let s ← tree.Sponges.new i2
  let i3 ← tree.COSET * width
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i3
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let i4 ← width + 1#usize
  let i5 ← tree.COSET * i4
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let a := Array.repeat 512#usize 0#u64
  let a1 := Array.repeat 512#usize 0#u64
  let a2 ← tree.leaf_state context
  let a3 ← tree.node_state
  let v2 ← tree.powers
  let a4 := Array.repeat 64#usize 0#u8
  let i6 ← 2#usize * cosets
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a4
      i6
  let shift ← glaze_proof.pcs.domain_shift
  let i7 ← 1#usize <<< p.log_leaves
  let step ← glaze_proof.field.Fp.root_of_unity i7
  tree.cap_loop { start := 0#usize, «end» := cosets } p.digest p.width 
    p.rows p.layers p.points p.combinations p.log_leaves p.positions 
    p.tests p.work polys cosets
    {
      four := s,
      x := z,
      words := z1,
      level := a,
      up := a1,
      leaf := a2,
      node := a3,
      powers := v2
    } out shift step

/-- [glaze_joined::tree::hashers]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.hashers
  (p : form.Params) (context : Slice Std.U8) :
  Result glaze_proof.pcs.Hashers
  := do
  let a ← tree.name context
  let s ← lift (Array.to_slice a)
  let h ← glaze_proof.hash.Hasher.with_context tree.LEAF s p.digest
  let h1 ← glaze_proof.hash.Hasher.new tree.NODE p.digest
  ok { leaf := h, node := h1, salt := 0#usize }

/-- [glaze_joined::tree::least]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.least_loop.body
  (out : Array Std.U64 4#usize) (bits : Std.U32) (first : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Option Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.U32))
    (Option Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some l =>
    let b := core.option.Option.is_none found
    if b
    then
      let i ← Array.index_usize out l
      let i1 ← 1#u64 <<< bits
      let i2 ← i1 - 1#u64
      let i3 ← lift (i &&& i2)
      if i3 = 0#u64
      then
        let i4 ← lift (UScalar.cast .U32 l)
        let i5 ← first + i4
        ok (cont (iter1, some i5))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [glaze_joined::tree::least]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.least_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize)
  (bits : Std.U32) (first : Std.U32) (found : Option Std.U32) :
  Result (Option Std.U32)
  := do
  loop
    (fun (iter1, found1) => tree.least_loop.body out bits first iter1 found1)
    (iter, found)

/-- [glaze_joined::tree::least]:
    Source: 'glaze/joined/src/tree.rs' -/
@[reducible]
def _root_.glaze_joined.tree.least
  (out : Array Std.U64 4#usize) (bits : Std.U32) (first : Std.U32) :
  Result (Option Std.U32)
  := do
  tree.least_loop { start := 0#usize, «end» := 4#usize } out bits first none

/-- [glaze_joined::tree::work]: loop body 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.work_loop0_loop0.body
  (first : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (input : Array Std.U64 36#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    36#usize)) (Array Std.U64 36#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some l =>
    let i ← lift (UScalar.cast .U64 first)
    let i1 ← lift (UScalar.cast .U64 l)
    let i2 ← i + i1
    let i3 ← 9#usize * l
    let i4 ← i3 + 8#usize
    let a ← Array.update input i4 i2
    ok (cont (iter1, a))

/-- [glaze_joined::tree::work]: loop 1:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.work_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (input : Array Std.U64 36#usize)
  (first : Std.U32) :
  Result (Array Std.U64 36#usize)
  := do
  loop
    (fun (iter1, input1) => tree.work_loop0_loop0.body first iter1 input1)
    (iter, input)

/-- [glaze_joined::tree::work]: loop body 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.tree.work_loop0.body
  (bits : Std.U32) («end» : Std.U32) (start : Array Std.U64 25#usize)
  (four : tree.Sponges) (input : Array Std.U64 36#usize)
  (out : Array Std.U64 4#usize) (first : Std.U32) (found : Option Std.U32) :
  Result (ControlFlow (tree.Sponges × (Array Std.U64 36#usize) × (Array Std.U64
    4#usize) × Std.U32 × (Option Std.U32)) (Option Std.U32))
  := do
  if first < «end»
  then
    let b := core.option.Option.is_none found
    if b
    then
      let input1 ←
        tree.work_loop0_loop0 { start := 0#usize, «end» := 4#usize } input
          first
      let s ← lift (Array.to_slice input1)
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let (four1, s2) ← tree.Sponges.hash four start s 9#usize s1
      let out1 := to_slice_mut_back s2
      let found1 ← tree.least out1 bits first
      let first1 ← first + 4#u32
      ok (cont (four1, input1, out1, first1, found1))
    else ok (done found)
  else ok (done found)

/-- [glaze_joined::tree::work]: loop 0:
    Source: 'glaze/joined/src/tree.rs' -/
@[rust_loop]
def _root_.glaze_joined.tree.work_loop0
  (bits : Std.U32) («end» : Std.U32) (start : Array Std.U64 25#usize)
  (four : tree.Sponges) (input : Array Std.U64 36#usize)
  (out : Array Std.U64 4#usize) (first : Std.U32) (found : Option Std.U32) :
  Result (Option Std.U32)
  := do
  loop
    (fun (four1, input1, out1, first1, found1) => tree.work_loop0.body bits
      «end» start four1 input1 out1 first1 found1)
    (four, input, out, first, found)

/-- [glaze_joined::tree::work]:
    Source: 'glaze/joined/src/tree.rs' -/
def _root_.glaze_joined.tree.work
  (label : Slice Std.U8) (digest : Array Std.U8 64#usize) (bits : Std.U32)
  («end» : Std.U32) :
  Result (Option Std.U32)
  := do
  let start ← tree.labelled label
  let s ← lift (Array.to_slice digest)
  let start1 ← tree.add_bytes start s
  let four ← tree.Sponges.new 1#usize
  let input := Array.repeat 36#usize 0#u64
  let out := Array.repeat 4#usize 0#u64
  tree.work_loop0 bits «end» start1 four input out 0#u32 none

end glaze_joined
