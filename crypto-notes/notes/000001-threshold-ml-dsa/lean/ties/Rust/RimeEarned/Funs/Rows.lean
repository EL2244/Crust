-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::rows::SIZES]
    Source: 'rime-earned/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.rows.SIZES : Array (Array Std.I64 9#usize) 9#usize :=
  Array.make 9#usize [
    Array.make 9#usize [
      5#i64, 1#i64, 5141#i64, 556#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      5#i64, 2#i64, 3872#i64, 492#i64, 123#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      5#i64, 3#i64, 4996#i64, 321#i64, 20#i64, 26#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      12#i64, 1#i64, 14260#i64, 298#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      12#i64, 2#i64, 18612#i64, 150#i64, 37#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      12#i64, 3#i64, 76109#i64, 31#i64, 2#i64, 3#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      12#i64, 4#i64, 61799#i64, 32#i64, 1#i64, 0#i64, 1#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      12#i64, 5#i64, 46669#i64, 38#i64, 1#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ],
    Array.make 9#usize [
      12#i64, 6#i64, 16589#i64, 103#i64, 1#i64, 0#i64, 0#i64, 0#i64, 0#i64
      ]
    ]

/-- [rime_earned::rows::sizes]: loop body 0:
    Source: 'rime-earned/src/rows.rs' -/
@[rust_loop_body]
def _root_.rime_earned.rows.sizes_loop.body
  (number : Std.U8) (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec params.Size) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    params.Size)) (alloc.vec.Vec params.Size))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let x ← Array.index_usize rows.SIZES a
    let a1 ← Array.index_usize rows.SIZES a
    let i ← Array.index_usize a1 1#usize
    let k ← lift (IScalar.hcast .Usize i)
    let i1 ← Array.index_usize x 0#usize
    let i2 ← lift (core.convert.num.FromU32U8.from number)
    let i3 ← I64.Insts.CoreConvertFromU32.from i2
    if i1 = i3
    then
      let i4 ← Array.index_usize x 2#usize
      let i5 ← lift (IScalar.hcast .U64 i4)
      if k < t
      then
        let i6 ← 3#usize + k
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) x
            { start := 3#usize, «end» := i6 }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneI64 s
        let out1 ←
          alloc.vec.Vec.push out ({ k, v := i5, w := v } : params.Size)
        ok (cont (iter1, out1))
      else
        let i6 ← 3#usize + t
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) x
            { start := 3#usize, «end» := i6 }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneI64 s
        let out1 ←
          alloc.vec.Vec.push out ({ k, v := i5, w := v } : params.Size)
        ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::rows::sizes]: loop 0:
    Source: 'rime-earned/src/rows.rs' -/
@[rust_loop]
def _root_.rime_earned.rows.sizes_loop
  (iter : core.ops.range.Range Std.Usize) (number : Std.U8) (t : Std.Usize)
  (out : alloc.vec.Vec params.Size) :
  Result (alloc.vec.Vec params.Size)
  := do
  loop
    (fun (iter1, out1) => rows.sizes_loop.body number t iter1 out1)
    (iter, out)

/-- [rime_earned::rows::sizes]:
    Source: 'rime-earned/src/rows.rs' -/
def _root_.rime_earned.rows.sizes
  (number : Std.U8) (t : Std.Usize) : Result (alloc.vec.Vec params.Size) := do
  let s ← lift (Array.to_slice rows.SIZES)
  let i := Slice.len s
  rows.sizes_loop { start := 0#usize, «end» := i } number t (alloc.vec.Vec.new
    params.Size)

/-- [rime_earned::rows::COUNTS]
    Source: 'rime-earned/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.rows.COUNTS : Array (Array Std.U64 25#usize) 9#usize :=
  let a := Array.repeat 25#usize 0#u64
  let a1 := Array.repeat 25#usize 0#u64
  let a2 := Array.repeat 25#usize 0#u64
  let a3 := Array.repeat 25#usize 0#u64
  Array.make 9#usize [
    Array.make 25#usize [
      570000000#u64, 451000000#u64, 339000000#u64, 238000000#u64,
      160000000#u64, 99300000#u64, 59200000#u64, 32800000#u64, 17300000#u64,
      8490000#u64, 3980000#u64, 1750000#u64, 728000#u64, 285000#u64,
      106000#u64, 37100#u64, 12200#u64, 3960#u64, 1160#u64, 344#u64, 96#u64,
      25#u64, 7#u64, 2#u64, 0#u64
      ],
    Array.make 25#usize [
      566000000#u64, 445000000#u64, 332000000#u64, 233000000#u64,
      155000000#u64, 95900000#u64, 56400000#u64, 31100000#u64, 16300000#u64,
      7910000#u64, 3660000#u64, 1590000#u64, 654000#u64, 254000#u64, 93100#u64,
      32400#u64, 10600#u64, 3330#u64, 970#u64, 289#u64, 79#u64, 21#u64, 5#u64,
      1#u64, 0#u64
      ],
    Array.make 25#usize [
      30500000#u64, 24700000#u64, 18800000#u64, 13700000#u64, 9310000#u64,
      6020000#u64, 3660000#u64, 2120000#u64, 1160000#u64, 595000#u64,
      291000#u64, 135000#u64, 58900#u64, 24500#u64, 9650#u64, 3630#u64,
      1300#u64, 437#u64, 144#u64, 44#u64, 14#u64, 4#u64, 2#u64, 1#u64, 0#u64
      ],
    Array.make 25#usize [
      57800000#u64, 45900000#u64, 34700000#u64, 24600000#u64, 16500000#u64,
      10400000#u64, 6180000#u64, 3460000#u64, 1830000#u64, 913000#u64,
      430000#u64, 192000#u64, 80400#u64, 32000#u64, 12100#u64, 4350#u64,
      1480#u64, 475#u64, 145#u64, 44#u64, 12#u64, 3#u64, 1#u64, 0#u64, 0#u64
      ],
    Array.make 25#usize [
      58000000#u64, 46200000#u64, 35000000#u64, 25000000#u64, 16900000#u64,
      10800000#u64, 6440000#u64, 3650000#u64, 1960000#u64, 990000#u64,
      472000#u64, 215000#u64, 92400#u64, 37800#u64, 14600#u64, 5390#u64,
      1910#u64, 632#u64, 206#u64, 64#u64, 19#u64, 5#u64, 2#u64, 0#u64, 0#u64
      ], a, a1, a2, a3
    ]

/-- [rime_earned::rows::ROWS]
    Source: 'rime-earned/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.rows.ROWS : Array (Array Std.U64 49#usize) 9#usize :=
  Array.make 9#usize [
    Array.make 49#usize [
      1#u64, 1#u64, 65#u64, 9#u64, 9#u64, 0#u64, 614#u64, 2342#u64, 6185#u64,
      22439#u64, 16#u64, 24#u64, 4#u64, 58#u64, 34#u64, 8#u64, 7#u64, 12#u64,
      11114667304062137285#u64, 12030563480259192664#u64,
      6739498861050102903#u64, 4#u64, 300#u64, 80714#u64, 4#u64, 3#u64,
      1024#u64, 55296#u64, 1152#u64, 9#u64, 19#u64, 304#u64, 21866#u64,
      28296000#u64, 3107300#u64, 0#u64, 0#u64, 0#u64, 16#u64, 14#u64,
      71300#u64, 3380#u64, 4439#u64, 11564189#u64, 50501#u64, 47#u64,
      1000000000#u64, 41171#u64, 363#u64
      ],
    Array.make 49#usize [
      2#u64, 1#u64, 65#u64, 13#u64, 13#u64, 0#u64, 808#u64, 3383#u64, 8103#u64,
      27020#u64, 22#u64, 31#u64, 3#u64, 58#u64, 34#u64, 9#u64, 8#u64, 11#u64,
      9718365657980595992#u64, 10672436395162161442#u64,
      7765183326587533556#u64, 6#u64, 500#u64, 123712#u64, 10#u64, 7#u64,
      2048#u64, 55296#u64, 1152#u64, 68#u64, 121#u64, 1936#u64, 24077#u64,
      28296000#u64, 3107300#u64, 0#u64, 0#u64, 0#u64, 16#u64, 14#u64,
      58300#u64, 3637#u64, 4651#u64, 12242714#u64, 34918#u64, 48#u64,
      1000000000#u64, 53318#u64, 458#u64
      ],
    Array.make 49#usize [
      5#u64, 2#u64, 65#u64, 7#u64, 10#u64, 0#u64, 477#u64, 1822#u64, 4363#u64,
      17453#u64, 16#u64, 22#u64, 3#u64, 44#u64, 34#u64, 9#u64, 8#u64, 10#u64,
      9806561335465988027#u64, 11033449601269437056#u64,
      8496332006061200525#u64, 4#u64, 200#u64, 51549#u64, 10#u64, 7#u64,
      2048#u64, 55296#u64, 1152#u64, 9#u64, 19#u64, 304#u64, 27846#u64,
      52499738#u64, 5765212#u64, 28296000#u64, 3107300#u64, 1286#u64, 16#u64,
      14#u64, 54200#u64, 3703#u64, 4594#u64, 13155577#u64, 36197#u64, 53#u64,
      50000000#u64, 61644#u64, 552#u64
      ],
    Array.make 49#usize [
      9#u64, 1#u64, 87#u64, 17#u64, 17#u64, 0#u64, 1342#u64, 4424#u64,
      10596#u64, 46729#u64, 22#u64, 32#u64, 4#u64, 85#u64, 41#u64, 8#u64,
      7#u64, 12#u64, 11109871201003877046#u64, 11813572292661208070#u64,
      7059923141947239968#u64, 6#u64, 550#u64, 206133#u64, 8#u64, 7#u64,
      1024#u64, 67968#u64, 1740#u64, 12#u64, 25#u64, 400#u64, 12637#u64,
      1048580#u64, 460926#u64, 0#u64, 0#u64, 0#u64, 13#u64, 13#u64, 176800#u64,
      834#u64, 4069#u64, 10199063#u64, 37031#u64, 47#u64, 100000000#u64,
      14626#u64, 148#u64
      ],
    Array.make 49#usize [
      10#u64, 1#u64, 87#u64, 17#u64, 17#u64, 0#u64, 1413#u64, 4424#u64,
      10596#u64, 51778#u64, 22#u64, 32#u64, 4#u64, 85#u64, 41#u64, 8#u64,
      7#u64, 11#u64, 11109871201003877046#u64, 11813572292661208070#u64,
      7327520614647564008#u64, 6#u64, 550#u64, 206133#u64, 1#u64, 1#u64,
      512#u64, 67968#u64, 1740#u64, 5#u64, 9#u64, 144#u64, 8874#u64,
      513807#u64, 212341#u64, 0#u64, 0#u64, 0#u64, 13#u64, 12#u64, 338500#u64,
      824#u64, 3759#u64, 9518854#u64, 42767#u64, 44#u64, 100000000#u64,
      7128#u64, 74#u64
      ],
    Array.make 49#usize [
      12#u64, 2#u64, 87#u64, 13#u64, 19#u64, 0#u64, 1027#u64, 4725#u64,
      9899#u64, 32412#u64, 22#u64, 31#u64, 3#u64, 52#u64, 34#u64, 7#u64, 7#u64,
      10#u64, 11478657306670185712#u64, 11787139460291381734#u64,
      8538494251160192282#u64, 6#u64, 500#u64, 178208#u64, 5#u64, 4#u64,
      4096#u64, 60416#u64, 1570#u64, 10#u64, 21#u64, 336#u64, 15370#u64,
      1144718#u64, 473078#u64, 513807#u64, 212341#u64, 2572#u64, 0#u64, 0#u64,
      258500#u64, 0#u64, 0#u64, 0#u64, 33275#u64, 343#u64, 0#u64, 0#u64, 0#u64
      ],
    Array.make 49#usize [
      13#u64, 3#u64, 87#u64, 13#u64, 19#u64, 3#u64, 976#u64, 4725#u64,
      8934#u64, 32412#u64, 22#u64, 31#u64, 3#u64, 56#u64, 34#u64, 7#u64, 8#u64,
      10#u64, 11478657306670185712#u64, 11203707598479161603#u64,
      8361180529101968256#u64, 6#u64, 500#u64, 178208#u64, 5#u64, 4#u64,
      4096#u64, 60416#u64, 1570#u64, 16#u64, 30#u64, 480#u64, 17148#u64,
      1510579#u64, 624270#u64, 700#u64, 450#u64, 0#u64, 0#u64, 0#u64,
      202600#u64, 0#u64, 0#u64, 0#u64, 63648#u64, 336#u64, 0#u64, 0#u64, 0#u64
      ],
    Array.make 49#usize [
      14#u64, 3#u64, 87#u64, 17#u64, 25#u64, 5#u64, 1342#u64, 4424#u64,
      10596#u64, 38619#u64, 22#u64, 32#u64, 4#u64, 84#u64, 41#u64, 8#u64,
      7#u64, 12#u64, 11109871201003877046#u64, 11813572292661208070#u64,
      6625355820371262278#u64, 6#u64, 550#u64, 206133#u64, 5#u64, 4#u64,
      4096#u64, 60416#u64, 1570#u64, 60#u64, 115#u64, 1840#u64, 18264#u64,
      1406277#u64, 581166#u64, 700#u64, 450#u64, 0#u64, 0#u64, 0#u64,
      178100#u64, 0#u64, 0#u64, 0#u64, 59399#u64, 349#u64, 0#u64, 0#u64, 0#u64
      ],
    Array.make 49#usize [
      17#u64, 3#u64, 87#u64, 17#u64, 25#u64, 3#u64, 1216#u64, 4424#u64,
      10596#u64, 38619#u64, 22#u64, 32#u64, 4#u64, 81#u64, 34#u64, 8#u64,
      7#u64, 12#u64, 11109871201003877046#u64, 11813572292661208070#u64,
      6625355820371262278#u64, 6#u64, 550#u64, 206133#u64, 4#u64, 3#u64,
      4096#u64, 60416#u64, 1570#u64, 129#u64, 196#u64, 3136#u64, 20193#u64,
      1849175#u64, 764200#u64, 700#u64, 450#u64, 0#u64, 0#u64, 0#u64,
      139600#u64, 0#u64, 0#u64, 0#u64, 41079#u64, 336#u64, 0#u64, 0#u64, 0#u64
      ]
    ]

/-- [rime_earned::rows::listed]: loop body 0:
    Source: 'rime-earned/src/rows.rs' -/
@[rust_loop_body]
def _root_.rime_earned.rows.listed_loop.body
  (number : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Option params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option params.Row))
    (Option params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ← Array.index_usize rows.ROWS a
    let i ← Array.index_usize a1 0#usize
    let i1 ← lift (core.convert.num.FromU64U8.from number)
    if i = i1
    then
      let a2 ← Array.index_usize rows.ROWS a
      let a3 ← Array.index_usize rows.COUNTS a
      let s ← lift (Array.to_slice a3)
      let a4 ← Array.index_usize rows.ROWS a
      let i2 ← Array.index_usize a4 3#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let v ← rows.sizes number i3
      let r ← params.build a2 s v
      ok (cont (iter1, some r))
    else ok (cont (iter1, out))

/-- [rime_earned::rows::listed]: loop 0:
    Source: 'rime-earned/src/rows.rs' -/
@[rust_loop]
def _root_.rime_earned.rows.listed_loop
  (iter : core.ops.range.Range Std.Usize) (number : Std.U8)
  (out : Option params.Row) :
  Result (Option params.Row)
  := do
  loop
    (fun (iter1, out1) => rows.listed_loop.body number iter1 out1)
    (iter, out)

/-- [rime_earned::rows::listed]:
    Source: 'rime-earned/src/rows.rs' -/
def _root_.rime_earned.rows.listed (number : Std.U8) : Result (Option params.Row) := do
  let s ← lift (Array.to_slice rows.ROWS)
  let i := Slice.len s
  rows.listed_loop { start := 0#usize, «end» := i } number none

/-- [rime_earned::rows::find]:
    Source: 'rime-earned/src/rows.rs' -/
def _root_.rime_earned.rows.find (number : Std.U8) : Result (Option params.Row) := do
  rows.listed number

/-- [rime_earned::params::{rime_earned::params::Row}::find]:
    Source: 'rime-earned/src/params.rs' -/
def _root_.rime_earned.params.Row.find (number : Std.U8) : Result (Option params.Row) := do
  rows.find number

/-- [rime_earned::rows::matrix_seed]:
    Source: 'rime-earned/src/rows.rs' -/
def _root_.rime_earned.rows.matrix_seed
  (_row : params.Row) (rho : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  ok rho

/-- [rime_earned::rows::mask_blocks]:
    Source: 'rime-earned/src/rows.rs' -/
def _root_.rime_earned.rows.mask_blocks (_row : params.Row) : Result Std.Usize := do
  ok 34#usize

end rime_earned
