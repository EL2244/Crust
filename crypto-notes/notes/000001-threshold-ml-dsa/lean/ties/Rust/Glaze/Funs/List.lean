-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.AllocSrcVecMod
import Rust.Glaze.Funs.Comb
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Key
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Ring
import Rust.Glaze.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::list::format_byte]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.format_byte (format : params.Format) : Result Std.U8 := do
  match format with
  | params.Format.MlDsa65 => ok 65#u8
  | params.Format.MlDsa87 => ok 87#u8

/-- [glaze::list::name]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.name (row : params.Row) : Result (Array Std.U8 16#usize) := do
  let out := Array.repeat 16#usize 0#u8
  let i ← list.format_byte row.format
  let out1 ← Array.update out 0#usize i
  let i1 ← lift (UScalar.cast .U8 row.cell_bits)
  let out2 ← Array.update out1 1#usize i1
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out2
      { start := 2#usize, «end» := 4#usize }
  let i2 ← lift (UScalar.cast .U16 row.signers)
  let a ← lift (core.num.U16.to_le_bytes i2)
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out3 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out3
      { start := 4#usize, «end» := 8#usize }
  let i3 ← lift (IScalar.hcast .U32 row.dev1)
  let a1 ← lift (core.num.U32.to_le_bytes i3)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let out4 := index_mut_back1 s5
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out4
      { start := 8#usize, «end» := 12#usize }
  let i4 ← lift (IScalar.hcast .U32 row.dev2)
  let a2 ← lift (core.num.U32.to_le_bytes i4)
  let s7 ← lift (Array.to_slice a2)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let out5 := index_mut_back2 s8
  let (s9, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out5
      { start := 12#usize }
  let i5 ← lift (IScalar.hcast .U32 row.dev0)
  let a3 ← lift (core.num.U32.to_le_bytes i5)
  let s10 ← lift (Array.to_slice a3)
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  ok (index_mut_back3 s11)

/-- [glaze::list::record]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.record_loop.body
  (numbers : Array Std.I64 21#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 168#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    168#usize)) (Array Std.U8 168#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i1, «end» := i3 }
    let i4 ← Array.index_usize numbers i
    let i5 ← lift (IScalar.hcast .U64 i4)
    let a ← lift (core.num.U64.to_le_bytes i5)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [glaze::list::record]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.record_loop
  (iter : core.ops.range.Range Std.Usize) (numbers : Array Std.I64 21#usize)
  (out : Array Std.U8 168#usize) :
  Result (Array Std.U8 168#usize)
  := do
  loop
    (fun (iter1, out1) => list.record_loop.body numbers iter1 out1)
    (iter, out)

/-- [glaze::list::record]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.record (row : params.Row) : Result (Array Std.U8 168#usize) := do
  let d ← params.derive row
  let i ← lift (UScalar.hcast .I64 row.number)
  let i1 ← list.format_byte row.format
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← Array.index_usize row.widths 0#usize
  let i4 ← Array.index_usize row.widths 1#usize
  let i5 ← lift (UScalar.hcast .I64 row.t)
  let i6 ← lift (UScalar.hcast .I64 row.n)
  let i7 ← lift (UScalar.hcast .I64 row.signers)
  let i8 ← lift (UScalar.hcast .I64 row.cell_bits)
  let i9 ← lift (UScalar.hcast .I64 row.chain)
  let i10 ← lift (UScalar.hcast .I64 row.per_block)
  let i11 ← comb.far d.level d.window
  let i12 ← lift (UScalar.hcast .I64 i11)
  let out := Array.repeat 168#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        i, i2, i3, i4, i5, i6, i7, i8, row.dev1, row.dev2, row.dev0, 
        row.b, row.level, i9, i10, row.bar, d.m0, d.b, d.half_b2_units,
        d.level, i12
        ]))
  let i13 := Slice.len s
  list.record_loop { start := 0#usize, «end» := i13 }
    (Array.make 21#usize [
      i, i2, i3, i4, i5, i6, i7, i8, row.dev1, row.dev2, row.dev0, row.b,
      row.level, i9, i10, row.bar, d.m0, d.b, d.half_b2_units, d.level, i12
      ]) out

/-- [glaze::list::{glaze::list::List}::rows]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.List.impl.rows (self : list.List) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.rows)

/-- [glaze::list::listed]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.listed
  (number : Std.U8) (kind : (params.Format × (Array Std.I64 2#usize)))
  (size : Array Std.Usize 3#usize) (cell_bits : Std.U32)
  (dev : Array Std.I64 3#usize) (test : Array Std.I64 2#usize)
  (chain : Std.Usize) (per_block : Std.Usize) (bar : Std.I64) :
  Result params.Row
  := do
  let (f, a) := kind
  let i ← Array.index_usize size 0#usize
  let i1 ← Array.index_usize size 1#usize
  let i2 ← Array.index_usize size 2#usize
  let i3 ← Array.index_usize dev 0#usize
  let i4 ← Array.index_usize dev 1#usize
  let i5 ← Array.index_usize test 0#usize
  let i6 ← Array.index_usize test 1#usize
  let i7 ← Array.index_usize dev 2#usize
  ok
    {
      format := f,
      t := i,
      n := i1,
      signers := i2,
      widths := a,
      dev1 := i3,
      dev2 := i4,
      b := i5,
      level := i6,
      chain,
      cell_bits,
      per_block,
      number,
      dev0 := i7,
      bar
    }

/-- [glaze::list::RIME]
    Source: 'glaze/core/src/list.rs' -/
@[global_simps, irreducible]
def _root_.glaze.list.RIME : (params.Format × (Array Std.I64 2#usize)) :=
  (params.Format.MlDsa87, params.WIDTHS_RIME_87)

/-- [glaze::list::ONE]
    Source: 'glaze/core/src/list.rs' -/
@[global_simps, irreducible]
def _root_.glaze.list.ONE : (params.Format × (Array Std.I64 2#usize)) :=
  (params.Format.MlDsa87, params.WIDTHS_ONE_87)

/-- [glaze::list::G65]
    Source: 'glaze/core/src/list.rs' -/
@[global_simps, irreducible]
def _root_.glaze.list.G65 : (params.Format × (Array Std.I64 2#usize)) :=
  (params.Format.MlDsa65, params.WIDTHS_65)

/-- [glaze::list::ROWS]
    Source: 'glaze/core/src/list.rs' -/
@[global_simps, irreducible]
def _root_.glaze.list.ROWS : Result (Array params.Row 50#usize) := do
  let r ←
    list.listed 1#u8 list.G65
      (Array.make 3#usize [ 5#usize, 7#usize, 5#usize ]) 11#u32
      (Array.make 3#usize [ 112500#i64, 24000#i64, 45000#i64 ])
      (Array.make 2#usize [ 798#i64, 1751#i64 ]) 11#usize 6#usize 4038#i64
  let r1 ←
    list.listed 2#u8 list.G65
      (Array.make 3#usize [ 6#usize, 9#usize, 6#usize ]) 11#u32
      (Array.make 3#usize [ 117500#i64, 25000#i64, 50000#i64 ])
      (Array.make 2#usize [ 880#i64, 2090#i64 ]) 12#usize 8#usize 3984#i64
  let r2 ←
    list.listed 3#u8 list.G65
      (Array.make 3#usize [ 7#usize, 10#usize, 7#usize ]) 11#u32
      (Array.make 3#usize [ 115000#i64, 25000#i64, 50000#i64 ])
      (Array.make 2#usize [ 969#i64, 2465#i64 ]) 13#usize 12#usize 3997#i64
  let r3 ←
    list.listed 4#u8 list.G65
      (Array.make 3#usize [ 8#usize, 12#usize, 8#usize ]) 11#u32
      (Array.make 3#usize [ 120000#i64, 25500#i64, 50000#i64 ])
      (Array.make 2#usize [ 1045#i64, 2826#i64 ]) 14#usize 17#usize 3945#i64
  let r4 ←
    list.listed 5#u8 list.G65
      (Array.make 3#usize [ 9#usize, 13#usize, 9#usize ]) 11#u32
      (Array.make 3#usize [ 120000#i64, 26000#i64, 55000#i64 ])
      (Array.make 2#usize [ 1106#i64, 3161#i64 ]) 15#usize 24#usize 3906#i64
  let r5 ←
    list.listed 6#u8 list.G65
      (Array.make 3#usize [ 11#usize, 15#usize, 11#usize ]) 11#u32
      (Array.make 3#usize [ 125000#i64, 27000#i64, 50000#i64 ])
      (Array.make 2#usize [ 1197#i64, 3764#i64 ]) 17#usize 44#usize 3764#i64
  let r6 ←
    list.listed 7#u8 list.G65
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ]) 11#u32
      (Array.make 3#usize [ 130000#i64, 28000#i64, 50000#i64 ])
      (Array.make 2#usize [ 1327#i64, 4518#i64 ]) 19#usize 95#usize 3553#i64
  let r7 ←
    list.listed 8#u8 list.G65
      (Array.make 3#usize [ 13#usize, 19#usize, 14#usize ]) 11#u32
      (Array.make 3#usize [ 125000#i64, 26500#i64, 55000#i64 ])
      (Array.make 2#usize [ 1084#i64, 3846#i64 ]) 17#usize 48#usize 3807#i64
  let r8 ←
    list.listed 9#u8 list.G65
      (Array.make 3#usize [ 13#usize, 19#usize, 16#usize ]) 11#u32
      (Array.make 3#usize [ 120000#i64, 25500#i64, 55000#i64 ])
      (Array.make 2#usize [ 890#i64, 3392#i64 ]) 16#usize 31#usize 3940#i64
  let r9 ←
    list.listed 10#u8 list.G65
      (Array.make 3#usize [ 13#usize, 19#usize, 19#usize ]) 11#u32
      (Array.make 3#usize [ 117500#i64, 25000#i64, 45000#i64 ])
      (Array.make 2#usize [ 758#i64, 3164#i64 ]) 15#usize 24#usize 3983#i64
  let r10 ←
    list.listed 11#u8 list.G65
      (Array.make 3#usize [ 14#usize, 20#usize, 14#usize ]) 11#u32
      (Array.make 3#usize [ 130000#i64, 28000#i64, 50000#i64 ])
      (Array.make 2#usize [ 1384#i64, 4881#i64 ]) 20#usize 136#usize 3554#i64
  let r11 ←
    list.listed 12#u8 list.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ]) 11#u32
      (Array.make 3#usize [ 135000#i64, 29000#i64, 60000#i64 ])
      (Array.make 2#usize [ 1533#i64, 5930#i64 ]) 23#usize 388#usize 3212#i64
  let r12 ←
    list.listed 13#u8 list.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 18#usize ]) 11#u32
      (Array.make 3#usize [ 130000#i64, 28000#i64, 50000#i64 ])
      (Array.make 2#usize [ 1250#i64, 5005#i64 ]) 20#usize 154#usize 3574#i64
  let r13 ←
    list.listed 14#u8 list.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 19#usize ]) 11#u32
      (Array.make 3#usize [ 127500#i64, 27500#i64, 55000#i64 ])
      (Array.make 2#usize [ 1107#i64, 4570#i64 ]) 19#usize 100#usize 3645#i64
  let r14 ←
    list.listed 15#u8 list.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 21#usize ]) 11#u32
      (Array.make 3#usize [ 125000#i64, 26500#i64, 50000#i64 ])
      (Array.make 2#usize [ 961#i64, 4189#i64 ]) 18#usize 68#usize 3824#i64
  let r15 ←
    list.listed 16#u8 list.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ]) 11#u32
      (Array.make 3#usize [ 122500#i64, 26000#i64, 50000#i64 ])
      (Array.make 2#usize [ 810#i64, 3877#i64 ]) 17#usize 50#usize 3892#i64
  let a := Array.repeat 3#usize 8#usize
  let r16 ←
    list.listed 17#u8 list.G65 a 11#u32
      (Array.make 3#usize [ 112500#i64, 24000#i64, 50000#i64 ])
      (Array.make 2#usize [ 774#i64, 2102#i64 ]) 12#usize 8#usize 4036#i64
  let a1 := Array.repeat 3#usize 12#usize
  let r17 ←
    list.listed 18#u8 list.G65 a1 11#u32
      (Array.make 3#usize [ 117500#i64, 25500#i64, 50000#i64 ])
      (Array.make 2#usize [ 905#i64, 2986#i64 ]) 15#usize 20#usize 3950#i64
  let a2 := Array.repeat 3#usize 16#usize
  let r18 ←
    list.listed 19#u8 list.G65 a2 11#u32
      (Array.make 3#usize [ 122500#i64, 26500#i64, 50000#i64 ])
      (Array.make 2#usize [ 1012#i64, 3844#i64 ]) 17#usize 48#usize 3851#i64
  let a3 := Array.repeat 3#usize 17#usize
  let r19 ←
    list.listed 20#u8 list.G65 a3 11#u32
      (Array.make 3#usize [ 125000#i64, 26500#i64, 55000#i64 ])
      (Array.make 2#usize [ 1032#i64, 4038#i64 ]) 18#usize 58#usize 3815#i64
  let a4 := Array.repeat 3#usize 20#usize
  let r20 ←
    list.listed 21#u8 list.G65 a4 11#u32
      (Array.make 3#usize [ 127500#i64, 27500#i64, 55000#i64 ])
      (Array.make 2#usize [ 1094#i64, 4635#i64 ]) 19#usize 106#usize 3664#i64
  let r21 ←
    list.listed 22#u8 list.ONE
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ]) 11#u32
      (Array.make 3#usize [ 110000#i64, 25000#i64, 50000#i64 ])
      (Array.make 2#usize [ 966#i64, 3312#i64 ]) 16#usize 28#usize 3770#i64
  let r22 ←
    list.listed 23#u8 list.ONE
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ]) 11#u32
      (Array.make 3#usize [ 110000#i64, 26500#i64, 50000#i64 ])
      (Array.make 2#usize [ 1100#i64, 4297#i64 ]) 18#usize 76#usize 3402#i64
  let a5 := Array.repeat 3#usize 17#usize
  let r23 ←
    list.listed 24#u8 list.ONE a5 11#u32
      (Array.make 3#usize [ 105000#i64, 24000#i64, 45000#i64 ])
      (Array.make 2#usize [ 748#i64, 2952#i64 ]) 15#usize 20#usize 3924#i64
  let r24 ←
    list.listed 25#u8 list.RIME
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ]) 11#u32
      (Array.make 3#usize [ 105000#i64, 23000#i64, 45000#i64 ])
      (Array.make 2#usize [ 715#i64, 2468#i64 ]) 13#usize 12#usize 4005#i64
  let r25 ←
    list.listed 26#u8 list.RIME
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ]) 11#u32
      (Array.make 3#usize [ 110000#i64, 24500#i64, 45000#i64 ])
      (Array.make 2#usize [ 806#i64, 3175#i64 ]) 15#usize 25#usize 3858#i64
  let r26 ←
    list.listed 27#u8 list.RIME
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ]) 11#u32
      (Array.make 3#usize [ 100000#i64, 21500#i64, 45000#i64 ])
      (Array.make 2#usize [ 452#i64, 2212#i64 ]) 13#usize 9#usize 4064#i64
  let a6 := Array.repeat 3#usize 17#usize
  let r27 ←
    list.listed 28#u8 list.RIME a6 11#u32
      (Array.make 3#usize [ 105000#i64, 22500#i64, 40000#i64 ])
      (Array.make 2#usize [ 550#i64, 2189#i64 ]) 13#usize 9#usize 4032#i64
  let r28 ←
    list.listed 101#u8 list.G65
      (Array.make 3#usize [ 5#usize, 7#usize, 5#usize ]) 10#u32
      (Array.make 3#usize [ 115000#i64, 20250#i64, 0#i64 ])
      (Array.make 2#usize [ 910#i64, 2000#i64 ]) 12#usize 8#usize 0#i64
  let r29 ←
    list.listed 102#u8 list.G65
      (Array.make 3#usize [ 6#usize, 9#usize, 6#usize ]) 10#u32
      (Array.make 3#usize [ 117500#i64, 20750#i64, 0#i64 ])
      (Array.make 2#usize [ 1030#i64, 2440#i64 ]) 13#usize 12#usize 0#i64
  let r30 ←
    list.listed 103#u8 list.G65
      (Array.make 3#usize [ 7#usize, 10#usize, 7#usize ]) 10#u32
      (Array.make 3#usize [ 120000#i64, 21250#i64, 0#i64 ])
      (Array.make 2#usize [ 1100#i64, 2790#i64 ]) 14#usize 18#usize 0#i64
  let r31 ←
    list.listed 104#u8 list.G65
      (Array.make 3#usize [ 8#usize, 12#usize, 8#usize ]) 10#u32
      (Array.make 3#usize [ 122500#i64, 22000#i64, 0#i64 ])
      (Array.make 2#usize [ 1190#i64, 3210#i64 ]) 15#usize 28#usize 0#i64
  let r32 ←
    list.listed 105#u8 list.G65
      (Array.make 3#usize [ 9#usize, 13#usize, 9#usize ]) 10#u32
      (Array.make 3#usize [ 125000#i64, 22500#i64, 0#i64 ])
      (Array.make 2#usize [ 1250#i64, 3560#i64 ]) 16#usize 41#usize 0#i64
  let r33 ←
    list.listed 106#u8 list.G65
      (Array.make 3#usize [ 11#usize, 15#usize, 11#usize ]) 10#u32
      (Array.make 3#usize [ 127500#i64, 23500#i64, 0#i64 ])
      (Array.make 2#usize [ 1360#i64, 4260#i64 ]) 18#usize 90#usize 0#i64
  let r34 ←
    list.listed 107#u8 list.G65
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ]) 10#u32
      (Array.make 3#usize [ 132500#i64, 24250#i64, 0#i64 ])
      (Array.make 2#usize [ 1520#i64, 5150#i64 ]) 21#usize 249#usize 0#i64
  let r35 ←
    list.listed 108#u8 list.G65
      (Array.make 3#usize [ 13#usize, 19#usize, 19#usize ]) 11#u32
      (Array.make 3#usize [ 120000#i64, 21250#i64, 0#i64 ])
      (Array.make 2#usize [ 858#i64, 3569#i64 ]) 16#usize 39#usize 0#i64
  let r36 ←
    list.listed 109#u8 list.G65
      (Array.make 3#usize [ 14#usize, 20#usize, 14#usize ]) 10#u32
      (Array.make 3#usize [ 132500#i64, 24750#i64, 0#i64 ])
      (Array.make 2#usize [ 1570#i64, 5520#i64 ]) 22#usize 375#usize 0#i64
  let r37 ←
    list.listed 110#u8 list.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 18#usize ]) 11#u32
      (Array.make 3#usize [ 132500#i64, 24000#i64, 0#i64 ])
      (Array.make 2#usize [ 1399#i64, 5583#i64 ]) 22#usize 372#usize 0#i64
  let r38 ←
    list.listed 111#u8 list.G65
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ]) 11#u32
      (Array.make 3#usize [ 122500#i64, 22000#i64, 0#i64 ])
      (Array.make 2#usize [ 931#i64, 4435#i64 ]) 19#usize 95#usize 0#i64
  let a7 := Array.repeat 3#usize 8#usize
  let r39 ←
    list.listed 112#u8 list.G65 a7 10#u32
      (Array.make 3#usize [ 115000#i64, 20500#i64, 0#i64 ])
      (Array.make 2#usize [ 890#i64, 2410#i64 ]) 13#usize 12#usize 0#i64
  let a8 := Array.repeat 3#usize 12#usize
  let r40 ←
    list.listed 113#u8 list.G65 a8 10#u32
      (Array.make 3#usize [ 122500#i64, 22000#i64, 0#i64 ])
      (Array.make 2#usize [ 1040#i64, 3420#i64 ]) 16#usize 35#usize 0#i64
  let a9 := Array.repeat 3#usize 16#usize
  let r41 ←
    list.listed 114#u8 list.G65 a9 10#u32
      (Array.make 3#usize [ 127500#i64, 23250#i64, 0#i64 ])
      (Array.make 2#usize [ 1160#i64, 4390#i64 ]) 19#usize 100#usize 0#i64
  let a10 := Array.repeat 3#usize 20#usize
  let r42 ←
    list.listed 115#u8 list.G65 a10 10#u32
      (Array.make 3#usize [ 130000#i64, 24500#i64, 0#i64 ])
      (Array.make 2#usize [ 1260#i64, 5310#i64 ]) 21#usize 296#usize 0#i64
  let r43 ←
    list.listed 116#u8 list.ONE
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ]) 11#u32
      (Array.make 3#usize [ 115000#i64, 22750#i64, 0#i64 ])
      (Array.make 2#usize [ 1115#i64, 3812#i64 ]) 17#usize 59#usize 0#i64
  let r44 ←
    list.listed 117#u8 list.ONE
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ]) 11#u32
      (Array.make 3#usize [ 120000#i64, 23750#i64, 0#i64 ])
      (Array.make 2#usize [ 1287#i64, 5006#i64 ]) 20#usize 228#usize 0#i64
  let r45 ←
    list.listed 118#u8 list.RIME
      (Array.make 3#usize [ 13#usize, 19#usize, 13#usize ]) 11#u32
      (Array.make 3#usize [ 112500#i64, 21250#i64, 0#i64 ])
      (Array.make 2#usize [ 808#i64, 2781#i64 ]) 14#usize 18#usize 0#i64
  let r46 ←
    list.listed 119#u8 list.RIME
      (Array.make 3#usize [ 13#usize, 19#usize, 19#usize ]) 11#u32
      (Array.make 3#usize [ 105000#i64, 19500#i64, 0#i64 ])
      (Array.make 2#usize [ 466#i64, 1975#i64 ]) 12#usize 8#usize 0#i64
  let r47 ←
    list.listed 120#u8 list.RIME
      (Array.make 3#usize [ 17#usize, 25#usize, 17#usize ]) 11#u32
      (Array.make 3#usize [ 120000#i64, 22750#i64, 0#i64 ])
      (Array.make 2#usize [ 908#i64, 3565#i64 ]) 16#usize 47#usize 0#i64
  let r48 ←
    list.listed 121#u8 list.RIME
      (Array.make 3#usize [ 17#usize, 25#usize, 25#usize ]) 11#u32
      (Array.make 3#usize [ 107500#i64, 20250#i64, 0#i64 ])
      (Array.make 2#usize [ 496#i64, 2418#i64 ]) 13#usize 12#usize 0#i64
  let a11 := Array.repeat 3#usize 17#usize
  let r49 ←
    list.listed 122#u8 list.RIME a11 11#u32
      (Array.make 3#usize [ 110000#i64, 20750#i64, 0#i64 ])
      (Array.make 2#usize [ 619#i64, 2456#i64 ]) 13#usize 13#usize 0#i64
  ok
    (Array.make 50#usize [
      r, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
      r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30,
      r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44,
      r45, r46, r47, r48, r49
      ])

/-- [glaze::list::row]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.row_loop.body
  (number : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (found : Option params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option params.Row))
    (Option params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let a ← list.ROWS
    let r ← Array.index_usize a i
    if r.number = number
    then
      let a1 ← list.ROWS
      let r1 ← Array.index_usize a1 i
      ok (cont (iter1, some r1))
    else ok (cont (iter1, found))

/-- [glaze::list::row]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.row_loop
  (iter : core.ops.range.Range Std.Usize) (number : Std.U8)
  (found : Option params.Row) :
  Result (Option params.Row)
  := do
  loop
    (fun (iter1, found1) => list.row_loop.body number iter1 found1)
    (iter, found)

/-- [glaze::list::row]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.row (number : Std.U8) : Result (Option params.Row) := do
  let a ← list.ROWS
  let s ← lift (Array.to_slice a)
  let i := Slice.len s
  list.row_loop { start := 0#usize, «end» := i } number none

/-- [glaze::list::{impl core::clone::Clone for glaze::list::List}::clone]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.List.Insts.CoreCloneClone.clone
  (self : list.List) : Result list.List := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.rows
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.sets
  ok { rows := v, sets := v1 }

/-- [glaze::list::ones]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.ones_loop.body
  (x : Std.U32) (iter : core.ops.range.Range Std.U32) (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done n)
  | some i =>
    let i1 ← x >>> i
    let i2 ← lift (i1 &&& 1#u32)
    let n1 ← n + i2
    ok (cont (iter1, n1))

/-- [glaze::list::ones]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.ones_loop
  (iter : core.ops.range.Range Std.U32) (x : Std.U32) (n : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, n1) => list.ones_loop.body x iter1 n1)
    (iter, n)

/-- [glaze::list::ones]:
    Source: 'glaze/core/src/list.rs' -/
@[reducible]
def _root_.glaze.list.ones (x : Std.U32) : Result Std.U32 := do
  list.ones_loop { start := 0#u32, «end» := 32#u32 } x 0#u32

/-- [glaze::list::{glaze::list::List}::new]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.List.new_loop0.body
  («class» : params.Row) (rows : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (centred1 : Bool)
  (sizes : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool ×
    Std.U64) (params.Row × Bool × Bool × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («class», ok1, centred1, sizes))
  | some i =>
    let b : Bool ←
      if i = 0#usize
      then ok true
      else
        do
        let i1 ← i - 1#usize
        let i2 ← Slice.index_usize rows i1
        let i3 ← Slice.index_usize rows i
        ok (i2 < i3)
    let i1 ← Slice.index_usize rows i
    let o1 ← list.row i1
    match o1 with
    | none => ok (cont (iter1, false, centred1, sizes))
    | some r =>
      let b1 ←
        params.Format.Insts.CoreCmpPartialEqFormat.eq r.format «class».format
      let b2 : Bool ←
        if b1
        then
          do
          let b3 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64
              r.widths «class».widths
          if b3
          then if r.t = «class».t
               then ok (r.n = «class».n)
               else ok false
          else ok false
        else ok false
      let b3 ← params.Row.centred r
      let i2 ← 1#u64 <<< r.signers
      let sizes1 ← lift (sizes ||| i2)
      ok (cont (iter1, (ok1 && b) && b2, centred1 || b3, sizes1))

/-- [glaze::list::{glaze::list::List}::new]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.List.new_loop0
  (iter : core.ops.range.Range Std.Usize) («class» : params.Row)
  (rows : Slice Std.U8) (ok1 : Bool) (centred1 : Bool) (sizes : Std.U64) :
  Result (params.Row × Bool × Bool × Std.U64)
  := do
  loop
    (fun (iter1, ok2, centred2, sizes1) => list.List.new_loop0.body «class»
      rows iter1 ok2 centred2 sizes1)
    (iter, ok1, centred1, sizes)

/-- [glaze::list::{glaze::list::List}::new]: loop body 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.List.new_loop1.body
  («class» : params.Row) (sets : Slice Std.U32) (sizes : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let b : Bool ←
      if i = 0#usize
      then ok true
      else
        do
        let i1 ← i - 1#usize
        let i2 ← Slice.index_usize sets i1
        let i3 ← Slice.index_usize sets i
        ok (i2 < i3)
    let b1 : Bool ←
      if «class».n < 32#usize
      then
        do
        let i1 ← Slice.index_usize sets i
        let i2 ← «class».n % 32#usize
        let i3 ← i1 >>> i2
        if i3 = 0#u32
        then
          let i4 ← Slice.index_usize sets i
          let i5 ← list.ones i4
          let i6 ← sizes >>> i5
          let i7 ← lift (i6 &&& 1#u64)
          ok (i7 = 1#u64)
        else ok false
      else ok false
    ok (cont (iter1, (ok1 && b) && b1))

/-- [glaze::list::{glaze::list::List}::new]: loop 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.List.new_loop1
  (iter : core.ops.range.Range Std.Usize) («class» : params.Row)
  (sets : Slice Std.U32) (ok1 : Bool) (sizes : Std.U64) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => list.List.new_loop1.body «class» sets sizes iter1 ok2)
    (iter, ok1)

/-- [glaze::list::{glaze::list::List}::new]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.List.new
  («class» : params.Row) (rows : Slice Std.U8) (sets : Slice Std.U32) :
  Result (Option list.List)
  := do
  let i := Slice.len rows
  let i1 := Slice.len rows
  let (class1, ok1, centred1, sizes) ←
    list.List.new_loop0 { start := 0#usize, «end» := i1 } «class» rows (i <
      256#usize) false 0#u64
  let i2 := Slice.len sets
  let ok2 ←
    list.List.new_loop1 { start := 0#usize, «end» := i2 } class1 sets ok1 sizes
  if ok2
  then
    if centred1
    then
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 rows
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 sets
      ok (some { rows := v, sets := v1 })
    else ok none
  else ok none

/-- [glaze::list::mask]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.mask_loop.body
  (set : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize) (m : Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let i1 ← Slice.index_usize set i
    let j ← lift (UScalar.cast .U32 i1)
    if j < 32#u32
    then let i2 ← 1#u32 <<< j
         let m1 ← lift (m ||| i2)
         ok (cont (iter1, m1))
    else ok (cont (iter1, m))

/-- [glaze::list::mask]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.mask_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize) (m : Std.U32)
  :
  Result Std.U32
  := do
  loop
    (fun (iter1, m1) => list.mask_loop.body set iter1 m1)
    (iter, m)

/-- [glaze::list::mask]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.mask (set : Slice Std.Usize) : Result Std.U32 := do
  let i := Slice.len set
  list.mask_loop { start := 0#usize, «end» := i } set 0#u32

/-- [glaze::list::{glaze::list::List}::serves]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.List.serves
  (self : list.List) (row : params.Row) (set : Slice Std.Usize) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global self.sets
  let listed : Bool ←
    if b
    then ok true
    else
      do
      let s := alloc.vec.Vec.deref self.sets
      let i ← list.mask set
      core.slice.Slice.contains core.cmp.PartialEqU32 s i
  let s := alloc.vec.Vec.deref self.rows
  let b1 ← core.slice.Slice.contains core.cmp.PartialEqU8 s row.number
  if b1
  then let i := Slice.len set
       if i = row.signers
       then ok listed
       else ok false
  else ok false

/-- [glaze::list::{glaze::list::List}::expand]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.List.expand_loop.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let sets1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sets s
    ok (cont (iter1, sets1))

/-- [glaze::list::{glaze::list::List}::expand]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.List.expand_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (sets : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sets1) => list.List.expand_loop.body v iter1 sets1)
    (iter, sets)

/-- [glaze::list::{glaze::list::List}::expand]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.List.expand
  (self : list.List) (fresh : Array Std.U8 32#usize)
  (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i := alloc.vec.Vec.len self.rows
  let i1 ← lift (UScalar.cast .U8 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s := alloc.vec.Vec.deref self.rows
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let i2 := alloc.vec.Vec.len self.sets
  let i3 ← lift (UScalar.cast .U32 i2)
  let a ← lift (core.num.U32.to_le_bytes i3)
  let s1 ← lift (Array.to_slice a)
  let sets ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let i4 := alloc.vec.Vec.len self.sets
  let sets1 ←
    list.List.expand_loop { start := 0#usize, «end» := i4 } self.sets sets
  let s2 ← lift (Array.to_slice fresh)
  let s3 := alloc.vec.Vec.deref ret1
  let s4 := alloc.vec.Vec.deref sets1
  let s5 ← lift (Array.to_slice (Array.make 3#usize [ s2, s3, s4 ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/deal-list") s5
  let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s7) ← draw.Draw.fill d s6
  ok (to_slice_mut_back s7)

/-- [glaze::list::{glaze::list::List}::seed]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.List.seed
  (self : list.List) (fresh : Array Std.U8 32#usize)
  (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  list.List.expand self fresh out

/-- [glaze::list::scale]: loop body 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.scale_loop0_loop0.body
  (d : Std.I64) (m : Std.I64) (next : Std.I64) :
  Result (ControlFlow Std.I64 Std.I64)
  := do
  let i ← next % m
  if i != 0#i64
  then let next1 ← next + d
       ok (cont next1)
  else ok (done next)

/-- [glaze::list::scale]: loop 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.scale_loop0_loop0
  (d : Std.I64) (m : Std.I64) (next : Std.I64) : Result Std.I64 := do
  loop
    (fun next1 => list.scale_loop0_loop0.body d m next1)
    next

/-- [glaze::list::scale]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.scale_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some step =>
    let m ← lift (UScalar.hcast .I64 step)
    let next ← list.scale_loop0_loop0 d m d
    ok (cont (iter1, next))

/-- [glaze::list::scale]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.scale_loop0
  (iter : core.ops.range.Range Std.Usize) (d : Std.I64) : Result Std.I64 := do
  loop
    (fun (iter1, d1) => list.scale_loop0.body iter1 d1)
    (iter, d)

/-- [glaze::list::scale]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.scale (row : params.Row) : Result Std.I64 := do
  let i ← row.n - row.t
  let i1 ← i + 2#usize
  list.scale_loop0 { start := 2#usize, «end» := i1 } 1#i64

/-- [glaze::list::{impl core::ops::drop::Drop for glaze::list::Entry}::drop]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.Entry.Insts.CoreOpsDropDrop.drop
  (self : list.Entry) : Result list.Entry := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.share
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.rest
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.kappa
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.digest
  ok
    { self with share := v, rest := v1, kappa := a, pairs := v2, digest := a1 }

/-- [glaze::list::values]: loop body 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.values_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize x j
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let a1 ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze::list::values]: loop 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (out : alloc.vec.Vec Std.U8) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.values_loop0_loop0.body x j iter1 out1)
    (iter, out)

/-- [glaze::list::values]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.values_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      list.values_loop0_loop0 { start := 0#usize, «end» := ring.N } x out j
    ok (cont (iter1, out1))

/-- [glaze::list::values]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.values_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.values_loop0.body x iter1 out1)
    (iter, out)

/-- [glaze::list::values]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.values
  (x : Slice (Array Std.I64 256#usize)) : Result (alloc.vec.Vec Std.U8) := do
  let i ← 8#usize * ring.N
  let i1 := Slice.len x
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len x
  list.values_loop0 { start := 0#usize, «end» := i3 } x out

/-- [glaze::list::digest]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.digest_loop0.body
  (a : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (kappa : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some t =>
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.hcast .U32 i)
    let a1 ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a1)
    let kappa1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 kappa s
    ok (cont (iter1, kappa1))

/-- [glaze::list::digest]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.digest_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (kappa : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, kappa1) => list.digest_loop0.body a iter1 kappa1)
    (iter, kappa)

/-- [glaze::list::digest]: loop body 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.digest_loop1.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (pairs : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 i1
    let s ← lift (Array.to_slice a)
    let pairs1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pairs s
    ok (cont (iter1, pairs1))

/-- [glaze::list::digest]: loop 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.digest_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (pairs : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, pairs1) => list.digest_loop1.body v v1 iter1 pairs1)
    (iter, pairs)

/-- [glaze::list::digest]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.digest
  (g : Array Std.U8 64#usize) (e : list.Entry) :
  Result (Array Std.U8 64#usize)
  := do
  let s := alloc.vec.Vec.deref e.share
  let share ← list.values s
  let s1 := alloc.vec.Vec.deref e.rest
  let rest ← list.values s1
  let i ← 4#usize * ring.N
  let i1 ← i / 2#usize
  let kappa := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← ring.N / 2#usize
  let kappa1 ←
    list.digest_loop0 { start := 0#usize, «end» := i2 } e.kappa kappa
  let i3 := alloc.vec.Vec.len e.set
  let i4 ← 32#usize * i3
  let pairs := alloc.vec.Vec.with_capacity Std.U8 i4
  let i5 := alloc.vec.Vec.len e.set
  let pairs1 ←
    list.digest_loop1 { start := 0#usize, «end» := i5 } e.set e.pairs pairs
  let s2 := alloc.vec.Vec.deref e.set
  let i6 ← list.mask s2
  let set ← lift (core.num.U32.to_le_bytes i6)
  let i7 ← lift (IScalar.hcast .U32 e.scale)
  let scale ← lift (core.num.U32.to_le_bytes i7)
  let s3 ← lift (Array.to_slice g)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ e.version ]))
  let i8 ← lift (UScalar.cast .U8 e.id)
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ i8 ]))
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ e.row ]))
  let s7 ← lift (Array.to_slice set)
  let s8 ← lift (Array.to_slice scale)
  let s9 := alloc.vec.Vec.deref share
  let s10 := alloc.vec.Vec.deref rest
  let s11 := alloc.vec.Vec.deref kappa1
  let s12 := alloc.vec.Vec.deref pairs1
  let s13 ←
    lift (Array.to_slice
      (Array.make 10#usize [ s3, s4, s5, s6, s7, s8, s9, s10, s11, s12 ]))
  let x ← draw.labelled (Rust.toStr "glaze/entry") s13
  let out ← mldsa.keccak.Xof.digest64 x
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) share
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) rest
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) kappa1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) pairs1
  ok out

/-- [glaze::list::long]: loop body 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.long_loop0_loop0.body
  (share : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let a ← Slice.index_usize share j
    let i1 ← Array.index_usize a i
    let i2 ← 1#i64 <<< 40#i32
    let i3 ← i2 - 1#i64
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let i5 ← lift (IScalar.hcast .U64 i4)
    let i6 ← 1#u64 <<< 41#i32
    let i7 ← i6 - 1#u64
    let i8 ← lift (IScalar.cast_fromBool .I64 (i5 >= i7))
    let over1 ← lift («over» ||| i8)
    ok (cont (iter1, over1))

/-- [glaze::list::long]: loop 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.long_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize)) («over» : Std.I64) (j : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, over1) => list.long_loop0_loop0.body share j iter1 over1)
    (iter, «over»)

/-- [glaze::list::long]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.long_loop0.body
  (share : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some j =>
    let over1 ←
      list.long_loop0_loop0 { start := 0#usize, «end» := ring.N } share «over» j
    ok (cont (iter1, over1))

/-- [glaze::list::long]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.long_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize)) («over» : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, over1) => list.long_loop0.body share iter1 over1)
    (iter, «over»)

/-- [glaze::list::long]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.long (share : Slice (Array Std.I64 256#usize)) : Result Bool := do
  let i := Slice.len share
  let «over» ← list.long_loop0 { start := 0#usize, «end» := i } share 0#i64
  ok («over» != 0#i64)

/-- [glaze::list::differences]: loop body 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.differences_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (y : Slice (Array Std.I64 256#usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (apart : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some i =>
    let a ← Slice.index_usize x j
    let i1 ← Array.index_usize a i
    let a1 ← Slice.index_usize y j
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (i1 ^^^ i2)
    let apart1 ← lift (apart ||| i3)
    ok (cont (iter1, apart1))

/-- [glaze::list::differences]: loop 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.differences_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (y : Slice (Array Std.I64 256#usize)) (apart : Std.I64) (j : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, apart1) => list.differences_loop0_loop0.body x y j iter1
      apart1)
    (iter, apart)

/-- [glaze::list::differences]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.differences_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (y : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (apart : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some j =>
    let apart1 ←
      list.differences_loop0_loop0 { start := 0#usize, «end» := ring.N } x y
        apart j
    ok (cont (iter1, apart1))

/-- [glaze::list::differences]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.differences_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (y : Slice (Array Std.I64 256#usize)) (apart : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, apart1) => list.differences_loop0.body x y iter1 apart1)
    (iter, apart)

/-- [glaze::list::differences]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.differences
  (x : Slice (Array Std.I64 256#usize)) (y : Slice (Array Std.I64 256#usize)) :
  Result Std.I64
  := do
  let i := Slice.len x
  list.differences_loop0 { start := 0#usize, «end» := i } x y 0#i64

/-- [glaze::list::bare]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.bare
  (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) :
  Result Bool
  := do
  let b ← key.blank rest
  let b1 ← key.blank share
  ok (b && (¬ b1))

/-- [glaze::list::load_entry]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.load_entry_loop0.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i1
    let (iter2, b) ←
      if i2 < i
      then
        do
        let b1 : Bool ←
          if i1 = 0#usize
          then ok true
          else
            do
            let i3 ← i1 - 1#usize
            let i4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) v i3
            let i5 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) v i1
            ok (i4 < i5)
        ok (iter1, b1)
      else ok (iter1, false)
    ok (cont (iter2, fits && b))

/-- [glaze::list::load_entry]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.load_entry_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => list.load_entry_loop0.body v i iter1 fits1)
    (iter, fits)

/-- [glaze::list::load_entry]: loop body 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.load_entry_loop1.body
  (a : Array Std.U8 64#usize) (made : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some i =>
    let i1 ← Array.index_usize made i
    let i2 ← Array.index_usize a i
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [glaze::list::load_entry]: loop 1:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.load_entry_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (made : Array Std.U8 64#usize) (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => list.load_entry_loop1.body a made iter1 differ1)
    (iter, differ)

/-- [glaze::list::load_entry]: loop body 2:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.load_entry_loop2.body
  (a : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (half : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some t =>
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.cast .I64 i)
    let a1 ← Array.update half t i1
    ok (cont (iter1, a1))

/-- [glaze::list::load_entry]: loop 2:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.load_entry_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (half : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, half1) => list.load_entry_loop2.body a iter1 half1)
    (iter, half)

/-- [glaze::list::load_entry]: loop body 3:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.load_entry_loop3.body
  (half : Array Std.I64 128#usize) (kappa : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (other : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done other)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← Array.index_usize half t
    let i2 ← lift (i ^^^ i1)
    let other1 ← lift (other ||| i2)
    ok (cont (iter1, other1))

/-- [glaze::list::load_entry]: loop 3:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.load_entry_loop3
  (iter : core.ops.range.Range Std.Usize) (half : Array Std.I64 128#usize)
  (kappa : Array Std.I64 256#usize) (other : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, other1) => list.load_entry_loop3.body half kappa iter1 other1)
    (iter, other)

/-- [glaze::list::load_entry]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.load_entry
  (g : Array Std.U8 64#usize) (list1 : list.List) (e : list.Entry) :
  Result ((core.result.Result session.Key list.Load) × list.Entry)
  := do
  if e.version != list.VERSION
  then ok (core.result.Result.Err list.Load.Unlisted, e)
  else
    let o ← list.row e.row
    let r ← core.option.Option.ok_or o list.Load.Unlisted
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← params.Format.l val.format
      let i1 ← params.Format.k val.format
      let polys ← i + i1
      let s := alloc.vec.Vec.deref e.set
      let b ← list.List.serves list1 val s
      let fits : Bool ←
        if b
        then
          do
          let s1 := alloc.vec.Vec.deref e.set
          let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s1 e.id
          if b1
          then let i2 := alloc.vec.Vec.len e.pairs
               ok (i2 = val.n)
          else ok false
        else ok false
      let i2 := alloc.vec.Vec.len e.share
      let b1 : Bool ←
        if i2 = polys
        then
          let i3 := alloc.vec.Vec.len e.rest
          if i3 = polys
          then do
               let i4 ← list.scale val
               ok (e.scale = i4)
          else ok false
        else ok false
      let i3 := alloc.vec.Vec.len e.set
      let fits1 ←
        list.load_entry_loop0 { start := 0#usize, «end» := i3 } e.set 
          val.n (fits && b1)
      if fits1
      then
        let made ← list.digest g e
        let differ ←
          list.load_entry_loop1 { start := 0#usize, «end» := 64#usize }
            e.digest made 0#u8
        let b2 ← ct.open core.core.marker.CopyBool (differ != 0#u8)
        if b2
        then ok (core.result.Result.Err list.Load.Damaged, e)
        else
          let s1 := alloc.vec.Vec.deref e.share
          let b3 ← list.long s1
          let b4 ← ct.open core.core.marker.CopyBool b3
          if b4
          then ok (core.result.Result.Err list.Load.Faulty, e)
          else
            let s2 := alloc.vec.Vec.deref e.share
            let s3 := alloc.vec.Vec.deref e.rest
            let i4 ← list.differences s2 s3
            let b5 ←
              ct.open core.core.marker.CopyBool ((val.n = val.t) && (i4 !=
                0#i64))
            if b5
            then ok (core.result.Result.Err list.Load.Faulty, e)
            else
              let d ← params.derive val
              let (v, v1) ←
                core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array
                  Std.I64 256#usize)) e.rest
              let half := Array.repeat 128#usize 0#i64
              let i5 ← ring.N / 2#usize
              let half1 ←
                list.load_entry_loop2 { start := 0#usize, «end» := i5 } 
                  e.kappa half
              let r1 ← key.design val d { x := v, scale := e.scale }
              match r1 with
              | core.result.Result.Ok p =>
                let (kappa, _) := p
                let i6 ← ring.N / 2#usize
                let other ←
                  list.load_entry_loop3 { start := 0#usize, «end» := i6 } half1
                    kappa 0#i64
                let b6 ← ct.open core.core.marker.CopyBool (other != 0#i64)
                if b6
                then
                  ok (core.result.Result.Err list.Load.Faulty,
                    { e with rest := v1 })
                else
                  let (v2, v3) ←
                    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                      (Array Std.I64 256#usize)) e.share
                  let a ← key.self_adjoint half1
                  let t ← key.shape val d { x := v, scale := e.scale } a
                  let (v4, v5) ←
                    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                      (Array Std.U8 32#usize)) e.pairs
                  let v6 ← alloc.vec.CloneVec.clone core.clone.CloneUsize e.set
                  let l ← list.List.Insts.CoreCloneClone.clone list1
                  ok (core.result.Result.Ok
                    {
                      id := e.id,
                      share := v2,
                      scale := e.scale,
                      tested := t,
                      pairs := v4,
                      set := v6,
                      group := g,
                      list := (some l)
                    }, { e with share := v3, rest := v1, pairs := v5 })
              | core.result.Result.Err _ =>
                ok (core.result.Result.Err list.Load.Faulty,
                  { e with rest := v1 })
      else ok (core.result.Result.Err list.Load.Unlisted, e)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          session.Key (core.convert.FromSame list.Load) residual
      ok (r1, e)

/-- [glaze::list::load]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.load
  (g : Array Std.U8 64#usize) (list1 : list.List) (e : list.Entry) :
  Result (core.result.Result session.Key list.Load)
  := do
  let (r, _) ← list.load_entry g list1 e
  ok r

end glaze
