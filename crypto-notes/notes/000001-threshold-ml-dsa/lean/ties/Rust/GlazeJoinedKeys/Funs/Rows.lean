-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
import Rust.GlazeJoinedKeys.Funs.Grid
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::rows::FINE]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.rows.FINE : Std.U32 := 120#u32

/-- [glaze_joined::rows::log_one_plus]: loop body 0:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rows.log_one_plus_loop.body
  (t : Std.I128) (iter : core.ops.range.Range Std.I128) (sum : Std.I128)
  (power : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I128) × Std.I128 × Std.I128)
    Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI128 iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← i % 2#i128
    let i2 ← if i1 = 1#i128
             then power / i
             else do
                  let i3 ← power / i
                  -. i3
    let sum1 ← sum + i2
    let power1 ← glaze.fixed.mul_shift power t rows.FINE
    ok (cont (iter1, sum1, power1))

/-- [glaze_joined::rows::log_one_plus]: loop 0:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_joined.rows.log_one_plus_loop
  (iter : core.ops.range.Range Std.I128) (t : Std.I128) (sum : Std.I128)
  (power : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1, power1) => rows.log_one_plus_loop.body t iter1 sum1
      power1)
    (iter, sum, power)

/-- [glaze_joined::rows::log_one_plus]:
    Source: 'glaze/joined/src/rows.rs' -/
@[reducible]
def _root_.glaze_joined.rows.log_one_plus (t : Std.I128) : Result Std.I128 := do
  rows.log_one_plus_loop { start := 1#i128, «end» := 17#i128 } t 0#i128 t

/-- [glaze_joined::rows::down]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.down (x : Std.I128) (s : Std.U32) : Result Std.I128 := do
  let i ← s - 1#u32
  let i1 ← 1#i128 <<< i
  let i2 ← x + i1
  i2 >>> s

/-- [glaze_joined::rows::SCALE]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.SCALE : Result Std.I128 := 6#i128 <<< 21#i32

/-- [glaze_joined::rows::LN2_WIDE]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.LN2_WIDE : Std.I128 := 58966440806378323534486035691038621100#i128

/-- [glaze_joined::rows::follows]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.follows (row : rows.Row) : Result rows.Follows := do
  let i ← 4017#i64 * row.b5
  let i1 ← i + 999999#i64
  let m0 ← i1 / 1000000#i64
  let i2 ← rows.SCALE
  let i3 ← glaze.fixed.ONE
  let i4 ← i2 * i3
  let i5 ← lift (IScalar.cast .I128 m0)
  let i6 ← i5 * glaze.fixed.LN2
  let scale ← glaze.fixed.div i4 i6
  let i7 ← lift (IScalar.cast .I128 m0)
  let i8 ← rows.SCALE
  let inverse_scale ← glaze.fixed.mul_div rows.LN2_WIDE i7 i8
  let i9 ← lift (IScalar.cast .I128 row.b5)
  let i10 ← scale * i9
  let i11 ← i10 / 100000#i128
  let i12 ← i11 >>> glaze.fixed.FRAC
  let b ← lift (IScalar.cast .I64 i12)
  let one ← 1#i128 <<< rows.FINE
  let i13 ← lift (IScalar.cast .I128 row.m1)
  let i14 ← 3#i128 <<< 22#i32
  let t ← glaze.fixed.mul_div rows.LN2_WIDE i13 i14
  let i15 ← one + t
  let i16 ← 128#u32 - rows.FINE
  let i17 ← i15 >>> i16
  let i18 ← lift (IScalar.hcast .U128 i17)
  let i19 ← one + t
  let i20 ← lift (IScalar.hcast .U128 i19)
  let i21 ← i20 <<< rows.FINE
  let i22 ← glaze.fixed.isqrt_wide i18 i21
  let root ← lift (UScalar.hcast .I128 i22)
  let i23 ← lift (IScalar.cast .I128 b)
  let i24 ← i23 * inverse_scale
  let i25 ← glaze.params.INVERSE_BITS - rows.FINE
  let big_b ← i24 >>> i25
  let b2 ← glaze.fixed.mul_shift big_b big_b rows.FINE
  let i26 ← rows.log_one_plus t
  let i27 ← i26 / 2#i128
  let i28 ← 257#i128 * i27
  let i29 ← one + t
  let i30 ← glaze.fixed.mul_div b2 one i29
  let i31 ← i30 / 2#i128
  let constant ← i28 - i31
  let i32 ← row.d0 * row.d0
  let i33 ← lift (IScalar.cast .I128 i32)
  let d2 ← glaze.fixed.mul_div one i33 100000000#i128
  let i34 ← b2 - d2
  let i35 ← one + t
  let i36 ← glaze.fixed.mul_div i34 one i35
  let i37 ← rows.FINE - glaze.fixed.FRAC
  let room ← i36 >>> i37
  let score ← glaze.params.derive { row.core with b := 1000#i64 }
  let i38 ← rows.FINE - glaze.fixed.FRAC
  let i39 ← i38 + 1#u32
  let i40 ← rows.down b2 i39
  let i41 ← glaze.params.units_of_nats i40
  let i42 ← glaze.fixed.mul_shift scale root rows.FINE
  let i43 ← glaze.fixed.mul_div inverse_scale one root
  let i44 ← 1#i128 <<< 72#i32
  let i45 ← i44 / 1000000#i128
  let i46 ← room + i45
  let i47 ← i46 / 2#i128
  let i48 ← rows.FINE - glaze.fixed.FRAC
  let i49 ← rows.down constant i48
  let i50 ← glaze.params.units_of_nats i49
  let i51 ← b * 25998000#i64
  let i52 ← 1#i64 <<< 20#i32
  let i53 ← i51 + i52
  let i54 ← i53 - 1#i64
  let i55 ← i54 >>> 20#i32
  let o ← form.Form.layout row.form
  let l ← lift (core.option.Option.unwrap_or o form.NARROW)
  let i56 ← rows.FINE - 96#u32
  let i57 ← i56 + 1#u32
  let i58 ← rows.down t i57
  let i59 ← b2 / 2#i128
  let i60 ← i59 + constant
  let i61 ← rows.FINE - 80#u32
  let i62 ← rows.down i60 i61
  let i63 ← rows.FINE - 96#u32
  let i64 ← rows.down root i63
  let i65 ← glaze.comb.far score.level score.window
  ok
    {
      score :=
        {
          score
            with
            m0,
            scale,
            inverse_scale,
            b,
            half_b2 := i40,
            half_b2_units := i41,
            slack := row.slack
        },
      check :=
        {
          score
            with
            m0,
            scale := i42,
            inverse_scale := i43,
            b,
            half_b2 := i47,
            half_b2_units := i41,
            slack := row.slack
        },
      numbers :=
        {
          m0,
          m1 := row.m1,
          b,
          constant := i50,
          slack := row.slack,
          n1 := i55,
          layout := l
        },
      half_t := i58,
      lift := i62,
      root := i64,
      far := i65
    }

/-- [glaze_joined::rows::RECORD]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.RECORD : Result Std.Usize := 8#usize * 27#usize

/-- [glaze_joined::rows::record]: loop body 0:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rows.record_loop0.body
  (numbers : Array Std.I64 27#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize numbers i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let a ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_joined::rows::record]: loop 0:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_joined.rows.record_loop0
  (iter : core.ops.range.Range Std.Usize) (numbers : Array Std.I64 27#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => rows.record_loop0.body numbers iter1 out1)
    (iter, out)

/-- [glaze_joined::rows::record]: loop body 1:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rows.record_loop1.body
  (a : Array Std.I64 2#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let a1 ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_joined::rows::record]: loop 1:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_joined.rows.record_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 2#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => rows.record_loop1.body a iter1 out1)
    (iter, out)

/-- [glaze_joined::rows::record]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.record (row : rows.Row) : Result (alloc.vec.Vec Std.U8) := do
  let f ← rows.follows row
  let b ←
    glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq row.core.format
      glaze.params.Format.MlDsa65
  let format ← if b
               then ok 65#i64
               else ok 87#i64
  let i ← lift (UScalar.hcast .I64 row.core.number)
  let i1 ← Array.index_usize row.core.widths 0#usize
  let i2 ← Array.index_usize row.core.widths 1#usize
  let i3 ← lift (UScalar.hcast .I64 row.core.t)
  let i4 ← lift (UScalar.hcast .I64 row.core.n)
  let i5 ← lift (UScalar.hcast .I64 row.core.signers)
  let i6 ← lift (UScalar.hcast .I64 row.core.cell_bits)
  let i7 ← lift (UScalar.hcast .I64 row.core.chain)
  let i8 ← lift (UScalar.hcast .I64 row.core.per_block)
  let i9 ← lift (UScalar.hcast .I64 row.comb)
  let i10 ← lift (UScalar.hcast .I64 row.centrings)
  let i11 ← lift (UScalar.hcast .I64 row.moves)
  let i12 ← lift (UScalar.hcast .I64 f.far)
  let i13 ← rows.RECORD
  let out := alloc.vec.Vec.with_capacity Std.U8 i13
  let s ←
    lift (Array.to_slice
      (Array.make 27#usize [
        i, format, i1, i2, i3, i4, i5, i6, row.core.dev1, row.core.dev2,
        row.core.dev0, row.b5, row.m1, row.d0, row.slack, row.core.level, i7,
        i8, i9, i10, i11, row.core.bar, f.numbers.m0, f.numbers.b,
        f.numbers.constant, f.numbers.n1, i12
        ]))
  let i14 := Slice.len s
  let out1 ←
    rows.record_loop0 { start := 0#usize, «end» := i14 }
      (Array.make 27#usize [
        i, format, i1, i2, i3, i4, i5, i6, row.core.dev1, row.core.dev2,
        row.core.dev0, row.b5, row.m1, row.d0, row.slack, row.core.level, i7,
        i8, i9, i10, i11, row.core.bar, f.numbers.m0, f.numbers.b,
        f.numbers.constant, f.numbers.n1, i12
        ]) out
  let i15 ← Array.index_usize row.groups 0#usize
  let i16 ← lift (UScalar.cast_fromBool .Usize (i15 > 0#i64))
  let i17 ← 2#usize * i16
  let out2 ←
    rows.record_loop1 { start := 0#usize, «end» := i17 } row.groups out1
  let b1 ←
    core.cmp.PartialEq.ne.trait_default form.Form.Insts.CoreCmpPartialEqForm
      row.form form.Form.PLAIN
  if b1
  then
    let i18 ← lift (UScalar.cast .U64 row.form.kind)
    let a ← lift (core.num.U64.to_le_bytes i18)
    let s1 ← lift (Array.to_slice a)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    let i19 ← lift (UScalar.cast .U64 row.form.level)
    let a1 ← lift (core.num.U64.to_le_bytes i19)
    let s2 ← lift (Array.to_slice a1)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
  else ok out2

/-- [glaze_joined::rows::TRIALS]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.rows.TRIALS : Std.Usize := 1024#usize

/-- [glaze_joined::rows::on]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.on
  (h : Std.I64) (rest : Std.I64) (row : rows.Row) : Result rows.Row := do
  ok { row with groups := (Array.make 2#usize [ h, rest ]) }

/-- [glaze_joined::rows::listed]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.listed
  (number : Std.U8) (kind : (glaze.params.Format × (Array Std.I64 2#usize)))
  (size : Array Std.Usize 3#usize) (dev : Array Std.I64 3#usize)
  (pad : Array Std.I64 4#usize) (test : Array Std.I64 5#usize) :
  Result rows.Row
  := do
  let (f, a) := kind
  let i ← Array.index_usize size 0#usize
  let i1 ← Array.index_usize size 1#usize
  let i2 ← Array.index_usize size 2#usize
  let i3 ← Array.index_usize dev 0#usize
  let i4 ← Array.index_usize dev 1#usize
  let i5 ← Array.index_usize test 0#usize
  let i6 ← Array.index_usize test 1#usize
  let i7 ← lift (IScalar.hcast .Usize i6)
  let i8 ← Array.index_usize test 2#usize
  let i9 ← lift (IScalar.hcast .Usize i8)
  let i10 ← Array.index_usize dev 2#usize
  let i11 ← Array.index_usize test 4#usize
  let i12 ← Array.index_usize test 3#usize
  let comb ← lift (IScalar.hcast .Usize i12)
  let i13 ← Array.index_usize pad 3#usize
  let slack ← i13 * 1000000#i64
  let i14 ← Array.index_usize pad 0#usize
  let i15 ← Array.index_usize pad 1#usize
  let i16 ← Array.index_usize pad 2#usize
  let a1 := Array.repeat 2#usize 0#i64
  ok
    {
      core :=
        {
          format := f,
          t := i,
          n := i1,
          signers := i2,
          widths := a,
          dev1 := i3,
          dev2 := i4,
          b := 0#i64,
          level := i5,
          chain := i7,
          cell_bits := 11#u32,
          per_block := i9,
          number,
          dev0 := i10,
          bar := i11
        },
      b5 := i14,
      m1 := i15,
      slack,
      comb,
      d0 := i16,
      centrings := 5#u32,
      moves := 10#u32,
      groups := a1,
      form := form.Form.PLAIN
    }

/-- [glaze_joined::rows::N87]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.N87 : (glaze.params.Format × (Array Std.I64 2#usize)) :=
  (glaze.params.Format.MlDsa87, Array.make 2#usize [ 700#i64, 450#i64 ])

/-- [glaze_joined::rows::G87]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.G87 : (glaze.params.Format × (Array Std.I64 2#usize)) :=
  (glaze.params.Format.MlDsa87, glaze.params.WIDTHS_RIME_87)

/-- [glaze_joined::rows::GROUPED]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.GROUPED : Result (Array rows.Row 10#usize) := do
  let r ←
    rows.listed 140#u8 rows.N87
      (Array.make 3#usize [ 7#usize, 10#usize, 7#usize ])
      (Array.make 3#usize [ 102500#i64, 25000#i64, 50000#i64 ])
      (Array.make 4#usize [ 3603#i64, 123#i64, 163#i64, 781#i64 ])
      (Array.make 5#usize [ 885#i64, 8#i64, 2#i64, 128#i64, 996#i64 ])
  let r1 ← rows.on 2#i64 2377#i64 r
  let r2 ←
    rows.listed 141#u8 rows.N87
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ])
      (Array.make 3#usize [ 100000#i64, 26000#i64, 50000#i64 ])
      (Array.make 4#usize [ 6411#i64, 137#i64, 161#i64, 1154#i64 ])
      (Array.make 5#usize [ 2486#i64, 13#i64, 12#i64, 128#i64, 978#i64 ])
  let r3 ← rows.on 3#i64 3598#i64 r2
  let r4 ←
    rows.listed 142#u8 rows.N87
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ])
      (Array.make 3#usize [ 105000#i64, 25500#i64, 60000#i64 ])
      (Array.make 4#usize [ 5981#i64, 125#i64, 161#i64, 1093#i64 ])
      (Array.make 5#usize [ 2320#i64, 13#i64, 10#i64, 128#i64, 984#i64 ])
  let r5 ← rows.on 4#i64 3034#i64 r4
  let r6 ←
    rows.listed 143#u8 rows.N87
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ])
      (Array.make 3#usize [ 105000#i64, 25500#i64, 50000#i64 ])
      (Array.make 4#usize [ 5718#i64, 121#i64, 161#i64, 1055#i64 ])
      (Array.make 5#usize [ 2219#i64, 12#i64, 9#i64, 128#i64, 988#i64 ])
  let r7 ← rows.on 5#i64 2736#i64 r6
  let r8 ←
    rows.listed 144#u8 rows.N87
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ])
      (Array.make 3#usize [ 100000#i64, 24000#i64, 50000#i64 ])
      (Array.make 4#usize [ 2856#i64, 49#i64, 0#i64, 699#i64 ])
      (Array.make 5#usize [ 1351#i64, 10#i64, 4#i64, 128#i64, 1006#i64 ])
  let r9 ← rows.on 3#i64 440#i64 r8
  let r10 ←
    rows.listed 145#u8 rows.N87
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ])
      (Array.make 3#usize [ 100000#i64, 24000#i64, 50000#i64 ])
      (Array.make 4#usize [ 2737#i64, 44#i64, 0#i64, 687#i64 ])
      (Array.make 5#usize [ 1295#i64, 9#i64, 4#i64, 128#i64, 1006#i64 ])
  let r11 ← rows.on 4#i64 404#i64 r10
  let r12 ←
    rows.listed 146#u8 rows.N87
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ])
      (Array.make 3#usize [ 102500#i64, 25500#i64, 50000#i64 ])
      (Array.make 4#usize [ 5858#i64, 146#i64, 162#i64, 1076#i64 ])
      (Array.make 5#usize [ 1980#i64, 12#i64, 7#i64, 128#i64, 988#i64 ])
  let r13 ← rows.on 2#i64 3869#i64 r12
  let r14 ←
    rows.listed 147#u8 rows.N87
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ])
      (Array.make 3#usize [ 102500#i64, 24500#i64, 50000#i64 ])
      (Array.make 4#usize [ 5343#i64, 132#i64, 162#i64, 1004#i64 ])
      (Array.make 5#usize [ 1807#i64, 11#i64, 6#i64, 128#i64, 1002#i64 ])
  let r15 ← rows.on 3#i64 2939#i64 r14
  let r16 ←
    rows.listed 148#u8 rows.N87
      (Array.make 3#usize [ 7#usize, 10#usize, 7#usize ])
      (Array.make 3#usize [ 97500#i64, 23500#i64, 50000#i64 ])
      (Array.make 4#usize [ 3510#i64, 120#i64, 163#i64, 770#i64 ])
      (Array.make 5#usize [ 861#i64, 8#i64, 2#i64, 128#i64, 1010#i64 ])
  let r17 ← rows.on 3#i64 1971#i64 r16
  let r18 ←
    rows.listed 149#u8 rows.G87
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ])
      (Array.make 3#usize [ 110000#i64, 27000#i64, 55000#i64 ])
      (Array.make 4#usize [ 8191#i64, 173#i64, 0#i64, 1417#i64 ])
      (Array.make 5#usize [ 3171#i64, 15#i64, 25#i64, 128#i64, 938#i64 ])
  let r19 ← rows.on 4#i64 3034#i64 r18
  ok (Array.make 10#usize [ r1, r3, r5, r7, r9, r11, r13, r15, r17, r19 ])

/-- [glaze_joined::rows::G65]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.G65 : (glaze.params.Format × (Array Std.I64 2#usize)) :=
  (glaze.params.Format.MlDsa65, glaze.params.WIDTHS_65)

/-- [glaze_joined::rows::ROWS]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.rows.ROWS : Result (Array rows.Row 15#usize) := do
  let r ←
    rows.listed 201#u8 rows.G87
      (Array.make 3#usize [ 7#usize, 10#usize, 7#usize ])
      (Array.make 3#usize [ 97500#i64, 24000#i64, 50000#i64 ])
      (Array.make 4#usize [ 4646#i64, 160#i64, 164#i64, 911#i64 ])
      (Array.make 5#usize [ 1141#i64, 9#i64, 3#i64, 128#i64, 1008#i64 ])
  let r1 ←
    rows.listed 202#u8 rows.G87
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ])
      (Array.make 3#usize [ 105000#i64, 25500#i64, 50000#i64 ])
      (Array.make 4#usize [ 6497#i64, 160#i64, 162#i64, 1167#i64 ])
      (Array.make 5#usize [ 2196#i64, 12#i64, 9#i64, 128#i64, 988#i64 ])
  let r2 ←
    rows.listed 203#u8 rows.G87
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ])
      (Array.make 3#usize [ 107500#i64, 26500#i64, 55000#i64 ])
      (Array.make 4#usize [ 7438#i64, 157#i64, 160#i64, 1305#i64 ])
      (Array.make 5#usize [ 2883#i64, 14#i64, 18#i64, 128#i64, 958#i64 ])
  let r3 ←
    rows.listed 204#u8 rows.G87
      (Array.make 3#usize [ 13#usize, 19#usize, 19#usize ])
      (Array.make 3#usize [ 102500#i64, 24500#i64, 55000#i64 ])
      (Array.make 4#usize [ 3299#i64, 67#i64, 0#i64, 746#i64 ])
      (Array.make 5#usize [ 1354#i64, 10#i64, 4#i64, 128#i64, 1000#i64 ])
  let r4 ←
    rows.listed 205#u8 rows.G87
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ])
      (Array.make 3#usize [ 102500#i64, 24500#i64, 50000#i64 ])
      (Array.make 4#usize [ 3670#i64, 62#i64, 0#i64, 788#i64 ])
      (Array.make 5#usize [ 1733#i64, 11#i64, 6#i64, 128#i64, 1000#i64 ])
  let a := Array.repeat 3#usize 17#usize
  let r5 ←
    rows.listed 206#u8 rows.G87 a
      (Array.make 3#usize [ 100000#i64, 25000#i64, 50000#i64 ])
      (Array.make 4#usize [ 5013#i64, 106#i64, 161#i64, 959#i64 ])
      (Array.make 5#usize [ 1945#i64, 11#i64, 7#i64, 128#i64, 996#i64 ])
  let a1 := Array.repeat 3#usize 5#usize
  let r6 ←
    rows.listed 207#u8 rows.G87 a1
      (Array.make 3#usize [ 95000#i64, 23500#i64, 45000#i64 ])
      (Array.make 4#usize [ 3146#i64, 129#i64, 163#i64, 730#i64 ])
      (Array.make 5#usize [ 647#i64, 8#i64, 2#i64, 128#i64, 1010#i64 ])
  let r7 ←
    rows.listed 211#u8 rows.G65
      (Array.make 3#usize [ 7#usize, 10#usize, 7#usize ])
      (Array.make 3#usize [ 117500#i64, 27000#i64, 55000#i64 ])
      (Array.make 4#usize [ 9225#i64, 320#i64, 163#i64, 1577#i64 ])
      (Array.make 5#usize [ 2262#i64, 13#i64, 10#i64, 128#i64, 988#i64 ])
  let r8 ←
    rows.listed 212#u8 rows.G65
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ])
      (Array.make 3#usize [ 130000#i64, 29500#i64, 60000#i64 ])
      (Array.make 4#usize [ 12893#i64, 321#i64, 260#i64, 2145#i64 ])
      (Array.make 5#usize [ 4335#i64, 18#i64, 79#i64, 64#i64, 895#i64 ])
  let r9 ←
    rows.listed 213#u8 rows.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ])
      (Array.make 3#usize [ 135000#i64, 31000#i64, 60000#i64 ])
      (Array.make 4#usize [ 14828#i64, 315#i64, 0#i64, 2450#i64 ])
      (Array.make 5#usize [ 5692#i64, 22#i64, 306#i64, 64#i64, 795#i64 ])
  let r10 ←
    rows.listed 214#u8 rows.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ])
      (Array.make 3#usize [ 125000#i64, 28500#i64, 55000#i64 ])
      (Array.make 4#usize [ 7328#i64, 126#i64, 0#i64, 1288#i64 ])
      (Array.make 5#usize [ 3436#i64, 16#i64, 32#i64, 64#i64, 946#i64 ])
  let r11 ←
    rows.listed 221#u8 rows.N87
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ])
      (Array.make 3#usize [ 102500#i64, 25000#i64, 55000#i64 ])
      (Array.make 4#usize [ 5480#i64, 115#i64, 161#i64, 1023#i64 ])
      (Array.make 5#usize [ 2128#i64, 12#i64, 9#i64, 128#i64, 996#i64 ])
  let r12 ←
    rows.listed 222#u8 rows.N87
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ])
      (Array.make 3#usize [ 100000#i64, 24500#i64, 50000#i64 ])
      (Array.make 4#usize [ 4745#i64, 117#i64, 162#i64, 923#i64 ])
      (Array.make 5#usize [ 1606#i64, 10#i64, 5#i64, 128#i64, 1000#i64 ])
  let r13 ←
    rows.listed 223#u8 rows.N87
      (Array.make 3#usize [ 7#usize, 10#usize, 7#usize ])
      (Array.make 3#usize [ 97500#i64, 23500#i64, 50000#i64 ])
      (Array.make 4#usize [ 3429#i64, 118#i64, 163#i64, 761#i64 ])
      (Array.make 5#usize [ 842#i64, 8#i64, 2#i64, 128#i64, 1010#i64 ])
  let r14 ←
    rows.listed 225#u8 rows.N87
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ])
      (Array.make 3#usize [ 100000#i64, 24000#i64, 50000#i64 ])
      (Array.make 4#usize [ 2556#i64, 44#i64, 0#i64, 670#i64 ])
      (Array.make 5#usize [ 1212#i64, 9#i64, 3#i64, 128#i64, 1008#i64 ])
  ok
    (Array.make 15#usize [
      r, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14
      ])

/-- [glaze_joined::rows::row]: loop body 0:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rows.row_loop0.body
  (number : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (found : Option rows.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option rows.Row))
    (Option rows.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let a ← rows.ROWS
    let r ← Array.index_usize a i
    if r.core.number = number
    then
      let a1 ← rows.ROWS
      let r1 ← Array.index_usize a1 i
      ok (cont (iter1, some r1))
    else ok (cont (iter1, found))

/-- [glaze_joined::rows::row]: loop 0:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_joined.rows.row_loop0
  (iter : core.ops.range.Range Std.Usize) (number : Std.U8)
  (found : Option rows.Row) :
  Result (Option rows.Row)
  := do
  loop
    (fun (iter1, found1) => rows.row_loop0.body number iter1 found1)
    (iter, found)

/-- [glaze_joined::rows::row]: loop body 1:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.rows.row_loop1.body
  (number : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (found : Option rows.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option rows.Row))
    (Option rows.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let a ← rows.GROUPED
    let r ← Array.index_usize a i
    if r.core.number = number
    then
      let a1 ← rows.GROUPED
      let r1 ← Array.index_usize a1 i
      ok (cont (iter1, some r1))
    else ok (cont (iter1, found))

/-- [glaze_joined::rows::row]: loop 1:
    Source: 'glaze/joined/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_joined.rows.row_loop1
  (iter : core.ops.range.Range Std.Usize) (number : Std.U8)
  (found : Option rows.Row) :
  Result (Option rows.Row)
  := do
  loop
    (fun (iter1, found1) => rows.row_loop1.body number iter1 found1)
    (iter, found)

/-- [glaze_joined::rows::row]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.row (number : Std.U8) : Result (Option rows.Row) := do
  let a ← rows.ROWS
  let s ← lift (Array.to_slice a)
  let i := Slice.len s
  let found ← rows.row_loop0 { start := 0#usize, «end» := i } number none
  let a1 ← rows.GROUPED
  let s1 ← lift (Array.to_slice a1)
  let i1 := Slice.len s1
  rows.row_loop1 { start := 0#usize, «end» := i1 } number found

/-- [glaze_joined::rows::formed]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.formed
  (number : Std.U8) (form1 : form.Form) : Result (Option rows.Row) := do
  let o ← form.Form.layout form1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o1 ← rows.row number
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← Array.index_usize val.groups 0#usize
      if i > 0#i64
      then
        let b ←
          core.cmp.PartialEq.ne.trait_default
            form.Form.Insts.CoreCmpPartialEqForm form1 form.Form.PLAIN
        if b
        then
          let b1 ←
            core.cmp.PartialEq.ne.trait_default
              form.Form.Insts.CoreCmpPartialEqForm form1 form.Form.TOSSED
          if b1
          then ok none
          else ok (some { val with form := form1 })
        else ok (some { val with form := form1 })
      else ok (some { val with form := form1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        rows.Row residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      rows.Row residual

/-- [glaze_joined::rows::scale]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.scale (row : rows.Row) : Result Std.I64 := do
  let i ← glaze.list.scale row.core
  let i1 ← grid.bits row
  i <<< i1

/-- [glaze_joined::rows::RESPONSE_PRIME]
    Source: 'glaze/joined/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.rows.RESPONSE_PRIME : Std.I64 := 1048573#i64

/-- [glaze_joined::rows::rest_variance]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.rest_variance (row : rows.Row) : Result Std.I64 := do
  let i ← Array.index_usize row.groups 0#usize
  if i > 0#i64
  then Array.index_usize row.groups 1#usize
  else
    match row.core.t.val with
    | 7 =>
      match row.core.n.val with
      | 10 =>
        match row.core.signers.val with
        | 7 => ok 1856#i64
        | _ => ok 1000#i64
      | _ => ok 1000#i64
    | 13 =>
      match row.core.n.val with
      | 19 =>
        match row.core.signers.val with
        | 13 => ok 2246#i64
        | 19 => ok 389#i64
        | _ => ok 1000#i64
      | _ => ok 1000#i64
    | 17 =>
      match row.core.n.val with
      | 25 =>
        match row.core.signers.val with
        | 17 => ok 2402#i64
        | 25 => ok 353#i64
        | _ => ok 1000#i64
      | _ => ok 1000#i64
    | _ => ok 1000#i64

/-- [glaze_joined::rows::{impl core::clone::Clone for glaze_joined::rows::Row}::clone]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.Row.Insts.CoreCloneClone.clone
  (self : rows.Row) : Result rows.Row := do
  ok self

/-- Trait implementation: [glaze_joined::rows::{impl core::clone::Clone for glaze_joined::rows::Row}]
    Source: 'glaze/joined/src/rows.rs' -/
@[reducible]
def _root_.glaze_joined.rows.Row.Insts.CoreCloneClone : core.clone.Clone rows.Row := {
  clone := rows.Row.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_joined::rows::{impl core::marker::Copy for glaze_joined::rows::Row}]
    Source: 'glaze/joined/src/rows.rs' -/
@[reducible]
def _root_.glaze_joined.rows.Row.Insts.CoreMarkerCopy : core.marker.Copy rows.Row := {
  cloneInst := rows.Row.Insts.CoreCloneClone
}

/-- [glaze_joined::rows::{impl core::clone::Clone for glaze_joined::rows::Follows}::clone]:
    Source: 'glaze/joined/src/rows.rs' -/
def _root_.glaze_joined.rows.Follows.Insts.CoreCloneClone.clone
  (self : rows.Follows) : Result rows.Follows := do
  ok self

/-- Trait implementation: [glaze_joined::rows::{impl core::clone::Clone for glaze_joined::rows::Follows}]
    Source: 'glaze/joined/src/rows.rs' -/
@[reducible]
def _root_.glaze_joined.rows.Follows.Insts.CoreCloneClone : core.clone.Clone rows.Follows := {
  clone := rows.Follows.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_joined::rows::{impl core::marker::Copy for glaze_joined::rows::Follows}]
    Source: 'glaze/joined/src/rows.rs' -/
@[reducible]
def _root_.glaze_joined.rows.Follows.Insts.CoreMarkerCopy : core.marker.Copy rows.Follows := {
  cloneInst := rows.Follows.Insts.CoreCloneClone
}

end glaze_joined
