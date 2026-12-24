-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingStreams.Types
import Rust.GlazeLastingStreams.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::lanes::LANES]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.lanes.LANES : Std.Usize := 4#usize

/-- [glaze_lasting::lanes::RATE]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.lanes.RATE : Std.Usize := 136#usize

/-- [glaze_lasting::lanes::WORDS]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.lanes.WORDS : Result Std.Usize := lanes.RATE / 8#usize

/-- [glaze_lasting::lanes::DOMAIN]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.lanes.DOMAIN : Std.U8 := 31#u8

/-- [glaze_lasting::lanes::append]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.append
  (out : alloc.vec.Vec Std.U8) (fields : Slice (Slice Std.U8))
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len fields
  if «from» < i
  then
    let s ← Slice.index_usize fields «from»
    let _ ← Slice.index_usize fields «from»
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i1 ← «from» + 1#usize
    lanes.append out1 fields i1
  else ok out
partial_fixpoint

/-- [glaze_lasting::lanes::prefix_bytes]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.prefix_bytes
  (label : Str) (fields : Slice (Slice Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← core.str.Str.as_bytes label
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out 32#usize 0#u8
  let out2 ← lanes.append out1 fields 0#usize
  let i := alloc.vec.Vec.len out2
  let i1 ← core.num.Usize.div_ceil i lanes.RATE
  let i2 ← i1 * lanes.RATE
  alloc.vec.Vec.resize core.clone.CloneU8 out2 i2 0#u8

/-- [glaze_lasting::lanes::word]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.word (bytes : Slice Std.U8) (i : Std.Usize) : Result Std.U64 := do
  let b := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let i1 ← 8#usize * i
  let i2 ← 8#usize * i
  let i3 ← i2 + 8#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := i1, «end» := i3 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let b1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes b1)

/-- [glaze_lasting::lanes::soak]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.soak_loop.body
  (bytes : Slice Std.U8) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some w =>
    let i ← lanes.WORDS
    let i1 ← i * block
    let i2 ← i1 + w
    let i3 ← lanes.word bytes i2
    let i4 ← Array.index_usize state w
    let i5 ← lift (i4 ^^^ i3)
    let a ← Array.update state w i5
    ok (cont (iter1, a))

/-- [glaze_lasting::lanes::soak]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.soak_loop
  (iter : core.ops.range.Range Std.Usize) (state : Array Std.U64 25#usize)
  (bytes : Slice Std.U8) (block : Std.Usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => lanes.soak_loop.body bytes block iter1 state1)
    (iter, state)

/-- [glaze_lasting::lanes::soak]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.soak
  (state : Array Std.U64 25#usize) (bytes : Slice Std.U8) (block : Std.Usize) :
  Result (Array Std.U64 25#usize)
  := do
  let i ← lanes.WORDS
  lanes.soak_loop { start := 0#usize, «end» := i } state bytes block

/-- [glaze_lasting::lanes::byte]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.byte
  (state : Array Std.U64 25#usize) (i : Std.Usize) :
  Result (Std.U8 × (Array Std.U64 25#usize))
  := do
  let i1 ← i % lanes.RATE
  let state1 ←
    if i1 = 0#usize
    then mldsa.keccak.keccak_p state 12#usize
    else ok state
  let i2 ← i % lanes.RATE
  let i3 ← i2 / 8#usize
  let i4 ← Array.index_usize state1 i3
  let i5 ← i % 8#usize
  let i6 ← 8#usize * i5
  let i7 ← i4 >>> i6
  let i8 ← lift (UScalar.cast .U8 i7)
  ok (i8, state1)

/-- [glaze_lasting::lanes::{impl core::clone::Clone for glaze_lasting::lanes::Prefix}::clone]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.Prefix.Insts.CoreCloneClone.clone
  (self : lanes.Prefix) : Result lanes.Prefix := do
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self
  ok a

/-- Trait implementation: [glaze_lasting::lanes::{impl core::clone::Clone for glaze_lasting::lanes::Prefix}]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[reducible]
def _root_.glaze_lasting.lanes.Prefix.Insts.CoreCloneClone : core.clone.Clone lanes.Prefix := {
  clone := lanes.Prefix.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::after]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Prefix.after_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some block =>
    let state1 ← lanes.soak state bytes block
    let state2 ← mldsa.keccak.keccak_p state1 12#usize
    ok (cont (iter1, state2))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::after]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Prefix.after_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (state : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => lanes.Prefix.after_loop.body bytes iter1 state1)
    (iter, state)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::after]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.Prefix.after (bytes : Slice Std.U8) : Result lanes.Prefix := do
  let state := Array.repeat 25#usize 0#u64
  let i := Slice.len bytes
  let i1 ← i / lanes.RATE
  let state1 ←
    lanes.Prefix.after_loop { start := 0#usize, «end» := i1 } bytes state
  ok state1

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::new]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.Prefix.new
  (label : Str) (fields : Slice (Slice Std.U8)) : Result lanes.Prefix := do
  let v ← lanes.prefix_bytes label fields
  let s := alloc.vec.Vec.deref v
  lanes.Prefix.after s

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::squeeze]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Prefix.squeeze_loop0.body
  (seed : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    25#usize)) (Array Std.U64 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some w =>
    let s ← lift (Array.to_slice seed)
    let i ← lanes.word s w
    let i1 ← 1#usize + w
    let i2 ← Array.index_usize state i1
    let i3 ← lift (i2 ^^^ i)
    let a ← Array.update state i1 i3
    ok (cont (iter1, a))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::squeeze]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Prefix.squeeze_loop0
  (iter : core.ops.range.Range Std.Usize) (seed : Array Std.U8 32#usize)
  (state : Array Std.U64 25#usize) :
  Result (Array Std.U64 25#usize)
  := do
  loop
    (fun (iter1, state1) => lanes.Prefix.squeeze_loop0.body seed iter1 state1)
    (iter, state)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::squeeze]: loop body 1:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Prefix.squeeze_loop1.body
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  (state : Array Std.U64 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    (Array Std.U64 25#usize)) ((Slice Std.U8) × (Array Std.U64 25#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, state))
  | some i =>
    let (i1, state1) ← lanes.byte state i
    let s ← Slice.update out i i1
    ok (cont (iter1, s, state1))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::squeeze]: loop 1:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Prefix.squeeze_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  (state : Array Std.U64 25#usize) :
  Result ((Slice Std.U8) × (Array Std.U64 25#usize))
  := do
  loop
    (fun (iter1, out1, state1) => lanes.Prefix.squeeze_loop1.body iter1 out1
      state1)
    (iter, out, state)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Prefix}::squeeze]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.Prefix.squeeze
  (self : lanes.Prefix) (head : Std.U64) (seed : Array Std.U8 32#usize)
  (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i ← Array.index_usize self 0#usize
  let i1 ← lift (i ^^^ head)
  let a ← Array.update self 0#usize i1
  let state ←
    lanes.Prefix.squeeze_loop0 { start := 0#usize, «end» := 4#usize } seed a
  let i2 ← lift (UScalar.cast .U64 lanes.DOMAIN)
  let i3 ← Array.index_usize state 5#usize
  let i4 ← lift (i3 ^^^ i2)
  let state1 ← Array.update state 5#usize i4
  let i5 ← 128#u64 <<< 56#i32
  let i6 ← lanes.WORDS
  let i7 ← i6 - 1#usize
  let i8 ← Array.index_usize state1 i7
  let i9 ← lift (i8 ^^^ i5)
  let a1 ← Array.update state1 i7 i9
  let i10 := Slice.len out
  let (out1, state2) ←
    lanes.Prefix.squeeze_loop1 { start := 0#usize, «end» := i10 } out a1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) state2
  ok out1

/-- [glaze_lasting::lanes::TURNS]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.lanes.TURNS : Array Std.U32 25#usize :=
  Array.make 25#usize [
    0#u32, 1#u32, 62#u32, 28#u32, 27#u32, 36#u32, 44#u32, 6#u32, 55#u32,
    20#u32, 3#u32, 10#u32, 43#u32, 25#u32, 39#u32, 41#u32, 45#u32, 15#u32,
    21#u32, 8#u32, 18#u32, 2#u32, 61#u32, 56#u32, 14#u32
    ]

/-- [glaze_lasting::lanes::CONSTANTS]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.CONSTANTS_loop.body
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

/-- [glaze_lasting::lanes::CONSTANTS]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.CONSTANTS_loop
  (constants : Array Std.U64 24#usize) (register : Std.U8) (i : Std.Usize) :
  Result (Array Std.U64 24#usize)
  := do
  loop
    (fun (constants1, register1, i1) => lanes.CONSTANTS_loop.body constants1
      register1 i1)
    (constants, register, i)

/-- [glaze_lasting::lanes::CONSTANTS]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.lanes.CONSTANTS : Result (Array Std.U64 24#usize) :=
  let constants := Array.repeat 24#usize 0#u64
  lanes.CONSTANTS_loop constants 1#u8 0#usize

/-- [glaze_lasting::lanes::row]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.row
  {L : Std.Usize} (a : Array (Array Std.U64 L) 25#usize)
  (d : Array Std.U64 5#usize) (next : Array (Array Std.U64 L) 25#usize)
  (l : Std.Usize) (y : Std.Usize) :
  Result (Array (Array Std.U64 L) 25#usize)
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
  let a1 ← Array.index_usize a i25
  let i26 ← Array.index_usize a1 l
  let i27 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 0#usize
  let i28 ← i27 % 5#usize
  let i29 ← Array.index_usize d i28
  let i30 ← lift (i26 ^^^ i29)
  let i31 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 0#usize
  let i32 ← Array.index_usize lanes.TURNS i31
  let i33 ← lift (core.num.U64.rotate_left i30 i32)
  let i34 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let a2 ← Array.index_usize a i34
  let i35 ← Array.index_usize a2 l
  let i36 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i37 ← i36 % 5#usize
  let i38 ← Array.index_usize d i37
  let i39 ← lift (i35 ^^^ i38)
  let i40 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 1#usize
  let i41 ← Array.index_usize lanes.TURNS i40
  let i42 ← lift (core.num.U64.rotate_left i39 i41)
  let i43 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let a3 ← Array.index_usize a i43
  let i44 ← Array.index_usize a3 l
  let i45 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i46 ← i45 % 5#usize
  let i47 ← Array.index_usize d i46
  let i48 ← lift (i44 ^^^ i47)
  let i49 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 2#usize
  let i50 ← Array.index_usize lanes.TURNS i49
  let i51 ← lift (core.num.U64.rotate_left i48 i50)
  let i52 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let a4 ← Array.index_usize a i52
  let i53 ← Array.index_usize a4 l
  let i54 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i55 ← i54 % 5#usize
  let i56 ← Array.index_usize d i55
  let i57 ← lift (i53 ^^^ i56)
  let i58 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 3#usize
  let i59 ← Array.index_usize lanes.TURNS i58
  let i60 ← lift (core.num.U64.rotate_left i57 i59)
  let i61 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let a5 ← Array.index_usize a i61
  let i62 ← Array.index_usize a5 l
  let i63 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i64 ← i63 % 5#usize
  let i65 ← Array.index_usize d i64
  let i66 ← lift (i62 ^^^ i65)
  let i67 ←
    Array.index_usize (Array.make 5#usize [ i4, i9, i14, i19, i24 ]) 4#usize
  let i68 ← Array.index_usize lanes.TURNS i67
  let i69 ← lift (core.num.U64.rotate_left i66 i68)
  let i70 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) 0#usize
  let i71 ← 0#usize + 1#usize
  let i72 ← i71 % 5#usize
  let i73 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i72
  let i74 ← lift (~~~ i73)
  let i75 ← 0#usize + 2#usize
  let i76 ← i75 % 5#usize
  let i77 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i76
  let i78 ← lift (i74 &&& i77)
  let i79 ← 5#usize * y
  let i80 ← 0#usize + i79
  let (a6, index_mut_back) ← Array.index_mut_usize next i80
  let i81 ← lift (i70 ^^^ i78)
  let a7 ← Array.update a6 l i81
  let i82 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) 1#usize
  let i83 ← 1#usize + 1#usize
  let i84 ← i83 % 5#usize
  let i85 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i84
  let i86 ← lift (~~~ i85)
  let i87 ← 1#usize + 2#usize
  let i88 ← i87 % 5#usize
  let i89 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i88
  let i90 ← lift (i86 &&& i89)
  let i91 ← 5#usize * y
  let i92 ← 1#usize + i91
  let next1 := index_mut_back a7
  let (a8, index_mut_back1) ← Array.index_mut_usize next1 i92
  let i93 ← lift (i82 ^^^ i90)
  let a9 ← Array.update a8 l i93
  let i94 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) 2#usize
  let i95 ← 2#usize + 1#usize
  let i96 ← i95 % 5#usize
  let i97 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i96
  let i98 ← lift (~~~ i97)
  let i99 ← 2#usize + 2#usize
  let i100 ← i99 % 5#usize
  let i101 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i100
  let i102 ← lift (i98 &&& i101)
  let i103 ← 5#usize * y
  let i104 ← 2#usize + i103
  let next2 := index_mut_back1 a9
  let (a10, index_mut_back2) ← Array.index_mut_usize next2 i104
  let i105 ← lift (i94 ^^^ i102)
  let a11 ← Array.update a10 l i105
  let i106 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) 3#usize
  let i107 ← 3#usize + 1#usize
  let i108 ← i107 % 5#usize
  let i109 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i108
  let i110 ← lift (~~~ i109)
  let i111 ← 3#usize + 2#usize
  let i112 ← i111 % 5#usize
  let i113 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i112
  let i114 ← lift (i110 &&& i113)
  let i115 ← 5#usize * y
  let i116 ← 3#usize + i115
  let next3 := index_mut_back2 a11
  let (a12, index_mut_back3) ← Array.index_mut_usize next3 i116
  let i117 ← lift (i106 ^^^ i114)
  let a13 ← Array.update a12 l i117
  let i118 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) 4#usize
  let i119 ← 4#usize + 1#usize
  let i120 ← i119 % 5#usize
  let i121 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i120
  let i122 ← lift (~~~ i121)
  let i123 ← 4#usize + 2#usize
  let i124 ← i123 % 5#usize
  let i125 ←
    Array.index_usize (Array.make 5#usize [ i33, i42, i51, i60, i69 ]) i124
  let i126 ← lift (i122 &&& i125)
  let i127 ← 5#usize * y
  let i128 ← 4#usize + i127
  let next4 := index_mut_back3 a13
  let (a14, index_mut_back4) ← Array.index_mut_usize next4 i128
  let i129 ← lift (i118 ^^^ i126)
  let a15 ← Array.update a14 l i129
  ok (index_mut_back4 a15)

/-- [glaze_lasting::lanes::round]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.round_loop.body
  {L : Std.Usize} (a : Array (Array Std.U64 L) 25#usize) (constant : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (next : Array (Array Std.U64 L) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    L) 25#usize)) (Array (Array Std.U64 L) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some l =>
    let a1 ← Array.index_usize a 0#usize
    let i ← Array.index_usize a1 l
    let i1 ← 0#usize + 5#usize
    let a2 ← Array.index_usize a i1
    let i2 ← Array.index_usize a2 l
    let i3 ← lift (i ^^^ i2)
    let i4 ← 0#usize + 10#usize
    let a3 ← Array.index_usize a i4
    let i5 ← Array.index_usize a3 l
    let i6 ← lift (i3 ^^^ i5)
    let i7 ← 0#usize + 15#usize
    let a4 ← Array.index_usize a i7
    let i8 ← Array.index_usize a4 l
    let i9 ← lift (i6 ^^^ i8)
    let i10 ← 0#usize + 20#usize
    let a5 ← Array.index_usize a i10
    let i11 ← Array.index_usize a5 l
    let i12 ← lift (i9 ^^^ i11)
    let a6 ← Array.index_usize a 1#usize
    let i13 ← Array.index_usize a6 l
    let i14 ← 1#usize + 5#usize
    let a7 ← Array.index_usize a i14
    let i15 ← Array.index_usize a7 l
    let i16 ← lift (i13 ^^^ i15)
    let i17 ← 1#usize + 10#usize
    let a8 ← Array.index_usize a i17
    let i18 ← Array.index_usize a8 l
    let i19 ← lift (i16 ^^^ i18)
    let i20 ← 1#usize + 15#usize
    let a9 ← Array.index_usize a i20
    let i21 ← Array.index_usize a9 l
    let i22 ← lift (i19 ^^^ i21)
    let i23 ← 1#usize + 20#usize
    let a10 ← Array.index_usize a i23
    let i24 ← Array.index_usize a10 l
    let i25 ← lift (i22 ^^^ i24)
    let a11 ← Array.index_usize a 2#usize
    let i26 ← Array.index_usize a11 l
    let i27 ← 2#usize + 5#usize
    let a12 ← Array.index_usize a i27
    let i28 ← Array.index_usize a12 l
    let i29 ← lift (i26 ^^^ i28)
    let i30 ← 2#usize + 10#usize
    let a13 ← Array.index_usize a i30
    let i31 ← Array.index_usize a13 l
    let i32 ← lift (i29 ^^^ i31)
    let i33 ← 2#usize + 15#usize
    let a14 ← Array.index_usize a i33
    let i34 ← Array.index_usize a14 l
    let i35 ← lift (i32 ^^^ i34)
    let i36 ← 2#usize + 20#usize
    let a15 ← Array.index_usize a i36
    let i37 ← Array.index_usize a15 l
    let i38 ← lift (i35 ^^^ i37)
    let a16 ← Array.index_usize a 3#usize
    let i39 ← Array.index_usize a16 l
    let i40 ← 3#usize + 5#usize
    let a17 ← Array.index_usize a i40
    let i41 ← Array.index_usize a17 l
    let i42 ← lift (i39 ^^^ i41)
    let i43 ← 3#usize + 10#usize
    let a18 ← Array.index_usize a i43
    let i44 ← Array.index_usize a18 l
    let i45 ← lift (i42 ^^^ i44)
    let i46 ← 3#usize + 15#usize
    let a19 ← Array.index_usize a i46
    let i47 ← Array.index_usize a19 l
    let i48 ← lift (i45 ^^^ i47)
    let i49 ← 3#usize + 20#usize
    let a20 ← Array.index_usize a i49
    let i50 ← Array.index_usize a20 l
    let i51 ← lift (i48 ^^^ i50)
    let a21 ← Array.index_usize a 4#usize
    let i52 ← Array.index_usize a21 l
    let i53 ← 4#usize + 5#usize
    let a22 ← Array.index_usize a i53
    let i54 ← Array.index_usize a22 l
    let i55 ← lift (i52 ^^^ i54)
    let i56 ← 4#usize + 10#usize
    let a23 ← Array.index_usize a i56
    let i57 ← Array.index_usize a23 l
    let i58 ← lift (i55 ^^^ i57)
    let i59 ← 4#usize + 15#usize
    let a24 ← Array.index_usize a i59
    let i60 ← Array.index_usize a24 l
    let i61 ← lift (i58 ^^^ i60)
    let i62 ← 4#usize + 20#usize
    let a25 ← Array.index_usize a i62
    let i63 ← Array.index_usize a25 l
    let i64 ← lift (i61 ^^^ i63)
    let i65 ← 0#usize + 4#usize
    let i66 ← i65 % 5#usize
    let i67 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i66
    let i68 ← 0#usize + 1#usize
    let i69 ← i68 % 5#usize
    let i70 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i69
    let i71 ← lift (core.num.U64.rotate_left i70 1#u32)
    let i72 ← lift (i67 ^^^ i71)
    let i73 ← 1#usize + 4#usize
    let i74 ← i73 % 5#usize
    let i75 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i74
    let i76 ← 1#usize + 1#usize
    let i77 ← i76 % 5#usize
    let i78 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i77
    let i79 ← lift (core.num.U64.rotate_left i78 1#u32)
    let i80 ← lift (i75 ^^^ i79)
    let i81 ← 2#usize + 4#usize
    let i82 ← i81 % 5#usize
    let i83 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i82
    let i84 ← 2#usize + 1#usize
    let i85 ← i84 % 5#usize
    let i86 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i85
    let i87 ← lift (core.num.U64.rotate_left i86 1#u32)
    let i88 ← lift (i83 ^^^ i87)
    let i89 ← 3#usize + 4#usize
    let i90 ← i89 % 5#usize
    let i91 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i90
    let i92 ← 3#usize + 1#usize
    let i93 ← i92 % 5#usize
    let i94 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i93
    let i95 ← lift (core.num.U64.rotate_left i94 1#u32)
    let i96 ← lift (i91 ^^^ i95)
    let i97 ← 4#usize + 4#usize
    let i98 ← i97 % 5#usize
    let i99 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i98
    let i100 ← 4#usize + 1#usize
    let i101 ← i100 % 5#usize
    let i102 ←
      Array.index_usize (Array.make 5#usize [ i12, i25, i38, i51, i64 ]) i101
    let i103 ← lift (core.num.U64.rotate_left i102 1#u32)
    let i104 ← lift (i99 ^^^ i103)
    let next1 ←
      lanes.row a (Array.make 5#usize [ i72, i80, i88, i96, i104 ]) next l
        0#usize
    let next2 ←
      lanes.row a (Array.make 5#usize [ i72, i80, i88, i96, i104 ]) next1 l
        1#usize
    let next3 ←
      lanes.row a (Array.make 5#usize [ i72, i80, i88, i96, i104 ]) next2 l
        2#usize
    let next4 ←
      lanes.row a (Array.make 5#usize [ i72, i80, i88, i96, i104 ]) next3 l
        3#usize
    let next5 ←
      lanes.row a (Array.make 5#usize [ i72, i80, i88, i96, i104 ]) next4 l
        4#usize
    let a26 ← Array.index_usize next5 0#usize
    let i105 ← Array.index_usize a26 l
    let i106 ← lift (i105 ^^^ constant)
    let (a27, index_mut_back) ← Array.index_mut_usize next5 0#usize
    let a28 ← Array.update a27 l i106
    let a29 := index_mut_back a28
    ok (cont (iter1, a29))

/-- [glaze_lasting::lanes::round]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.round_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 L) 25#usize)
  (next : Array (Array Std.U64 L) 25#usize) (constant : Std.U64) :
  Result (Array (Array Std.U64 L) 25#usize)
  := do
  loop
    (fun (iter1, next1) => lanes.round_loop.body a constant iter1 next1)
    (iter, next)

/-- [glaze_lasting::lanes::round]:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[reducible]
def _root_.glaze_lasting.lanes.round
  {L : Std.Usize} (a : Array (Array Std.U64 L) 25#usize)
  (next : Array (Array Std.U64 L) 25#usize) (constant : Std.U64) :
  Result (Array (Array Std.U64 L) 25#usize)
  := do
  lanes.round_loop { start := 0#usize, «end» := L } a next constant

/-- [glaze_lasting::lanes::{impl core::ops::drop::Drop for glaze_lasting::lanes::Sponges<L>}::drop]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.Sponges.Insts.CoreOpsDropDrop.drop
  {L : Std.Usize} (self : lanes.Sponges L) : Result (lanes.Sponges L) := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize L
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.state
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize L
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.between
  ok { state := a, between := a1 }

/-- Trait implementation: [glaze_lasting::lanes::{impl core::ops::drop::Drop for glaze_lasting::lanes::Sponges<L>}]
    Source: 'glaze/lasting/src/lanes.rs' -/
@[reducible]
def _root_.glaze_lasting.lanes.Sponges.Insts.CoreOpsDropDrop (L : Std.Usize) : core.ops.drop.Drop
  (lanes.Sponges L) := {
  drop := lanes.Sponges.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::empty]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.Sponges.empty (L : Std.Usize) : Result (lanes.Sponges L) := do
  let a := Array.repeat L 0#u64
  let a1 := Array.repeat 25#usize a
  let a2 := Array.repeat L 0#u64
  let a3 := Array.repeat 25#usize a2
  ok { state := a1, between := a3 }

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::next]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Sponges.next_loop.body
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lanes.Sponges L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges L))
    (lanes.Sponges L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let a ← lanes.CONSTANTS
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize a i1
    let a1 ← lanes.round self.state self.between i2
    let a2 ← lanes.CONSTANTS
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize a2 i4
    let a3 ← lanes.round a1 self.state i5
    ok (cont (iter1, { state := a3, between := a1 }))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::next]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Sponges.next_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lanes.Sponges L) :
  Result (lanes.Sponges L)
  := do
  loop
    (fun (iter1, self1) => lanes.Sponges.next_loop.body iter1 self1)
    (iter, self)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::next]:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[reducible]
def _root_.glaze_lasting.lanes.Sponges.next
  {L : Std.Usize} (self : lanes.Sponges L) : Result (lanes.Sponges L) := do
  lanes.Sponges.next_loop { start := 6#usize, «end» := 12#usize } self

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::start]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Sponges.start_loop0.body
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lanes.Sponges L) («prefix» : lanes.Prefix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges L) ×
    lanes.Prefix) (lanes.Sponges L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let i ← Array.index_usize «prefix» w
    let a := Array.repeat L i
    let a1 ← Array.update self.state w a
    ok (cont (iter1, { self with state := a1 }, «prefix»))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::start]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Sponges.start_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lanes.Sponges L) («prefix» : lanes.Prefix) :
  Result (lanes.Sponges L)
  := do
  loop
    (fun (iter1, self1, prefix1) => lanes.Sponges.start_loop0.body iter1 self1
      prefix1)
    (iter, self, «prefix»)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::start]: loop body 2:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Sponges.start_loop1_loop0.body
  {L : Std.Usize} (seeds : Array (Array Std.U64 L) 4#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 L) 25#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    L) 25#usize)) (Array (Array Std.U64 L) 25#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some w =>
    let a1 ← Array.index_usize seeds w
    let i ← Array.index_usize a1 l
    let i1 ← 1#usize + w
    let a2 ← Array.index_usize a i1
    let i2 ← Array.index_usize a2 l
    let i3 ← lift (i2 ^^^ i)
    let (a3, index_mut_back) ← Array.index_mut_usize a i1
    let a4 ← Array.update a3 l i3
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::start]: loop 2:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Sponges.start_loop1_loop0
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 L) 25#usize)
  (seeds : Array (Array Std.U64 L) 4#usize) (l : Std.Usize) :
  Result (Array (Array Std.U64 L) 25#usize)
  := do
  loop
    (fun (iter1, a1) => lanes.Sponges.start_loop1_loop0.body seeds l iter1 a1)
    (iter, a)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::start]: loop body 1:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Sponges.start_loop1.body
  {L : Std.Usize} (heads : Array Std.U64 L)
  (seeds : Array (Array Std.U64 L) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (self : lanes.Sponges L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges L))
    (lanes.Sponges L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ← Array.index_usize heads l
    let a ← Array.index_usize self.state 0#usize
    let i1 ← Array.index_usize a l
    let i2 ← lift (i1 ^^^ i)
    let (a1, index_mut_back) ← Array.index_mut_usize self.state 0#usize
    let a2 ← Array.update a1 l i2
    let a3 := index_mut_back a2
    let a4 ←
      lanes.Sponges.start_loop1_loop0 { start := 0#usize, «end» := 4#usize } a3
        seeds l
    let i3 ← lift (UScalar.cast .U64 lanes.DOMAIN)
    let a5 ← Array.index_usize a4 5#usize
    let i4 ← Array.index_usize a5 l
    let i5 ← lift (i4 ^^^ i3)
    let (a6, index_mut_back1) ← Array.index_mut_usize a4 5#usize
    let a7 ← Array.update a6 l i5
    let i6 ← 128#u64 <<< 56#i32
    let i7 ← lanes.WORDS
    let i8 ← i7 - 1#usize
    let a8 := index_mut_back1 a7
    let a9 ← Array.index_usize a8 i8
    let i9 ← Array.index_usize a9 l
    let i10 ← lift (i9 ^^^ i6)
    let (a10, index_mut_back2) ← Array.index_mut_usize a8 i8
    let a11 ← Array.update a10 l i10
    let a12 := index_mut_back2 a11
    ok (cont (iter1, { self with state := a12 }))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::start]: loop 1:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Sponges.start_loop1
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lanes.Sponges L) (heads : Array Std.U64 L)
  (seeds : Array (Array Std.U64 L) 4#usize) :
  Result (lanes.Sponges L)
  := do
  loop
    (fun (iter1, self1) => lanes.Sponges.start_loop1.body heads seeds iter1
      self1)
    (iter, self)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::start]:
    Source: 'glaze/lasting/src/lanes.rs' -/
def _root_.glaze_lasting.lanes.Sponges.start
  {L : Std.Usize} (self : lanes.Sponges L) («prefix» : lanes.Prefix)
  (heads : Array Std.U64 L) (seeds : Array (Array Std.U64 L) 4#usize) :
  Result (lanes.Sponges L)
  := do
  let self1 ←
    lanes.Sponges.start_loop0 { start := 0#usize, «end» := 25#usize } self
      «prefix»
  let self2 ←
    lanes.Sponges.start_loop1 { start := 0#usize, «end» := L } self1 heads
      seeds
  lanes.Sponges.next self2

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::whole]: loop body 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.lanes.Sponges.whole_loop.body
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lanes.Sponges L) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lanes.Sponges L))
    (lanes.Sponges L))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let a ← lanes.CONSTANTS
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize a i1
    let a1 ← lanes.round self.state self.between i2
    let a2 ← lanes.CONSTANTS
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize a2 i4
    let a3 ← lanes.round a1 self.state i5
    ok (cont (iter1, { state := a3, between := a1 }))

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::whole]: loop 0:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[rust_loop]
def _root_.glaze_lasting.lanes.Sponges.whole_loop
  {L : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : lanes.Sponges L) :
  Result (lanes.Sponges L)
  := do
  loop
    (fun (iter1, self1) => lanes.Sponges.whole_loop.body iter1 self1)
    (iter, self)

/-- [glaze_lasting::lanes::{glaze_lasting::lanes::Sponges<L>}::whole]:
    Source: 'glaze/lasting/src/lanes.rs' -/
@[reducible]
def _root_.glaze_lasting.lanes.Sponges.whole
  {L : Std.Usize} (self : lanes.Sponges L) : Result (lanes.Sponges L) := do
  lanes.Sponges.whole_loop { start := 0#usize, «end» := 12#usize } self

end glaze_lasting
