-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoKeys.Types
import Rust.PingoKeys.Models
import Rust.PingoKeys.Funs.Memory
import Rust.PingoKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::ramp::GRID]
    Source: 'glaze/shared/src/ramp.rs' -/
@[global_simps, irreducible] def _root_.pingo.ramp.GRID : Std.U32 := 10#u32

/-- [pingo::ramp::SIZE]
    Source: 'glaze/shared/src/ramp.rs' -/
@[global_simps, irreducible]
def _root_.pingo.ramp.SIZE : Result Std.Usize := do
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  256#usize * i2

/-- [pingo::ramp::RAMP]
    Source: 'glaze/shared/src/ramp.rs' -/
@[global_simps, irreducible]
def _root_.pingo.ramp.RAMP : Array (Array Std.U64 11#usize) 10#usize :=
  Array.make 10#usize [
    Array.make 11#usize [
      5#u64, 3#u64, 2#u64, 198298641#u64, 8322213#u64, 224716716#u64,
      9430928#u64, 356553#u64, 133444#u64, 0#u64, 0#u64
      ],
    Array.make 11#usize [
      7#u64, 3#u64, 3#u64, 291359844#u64, 12227812#u64, 668605613#u64,
      28060091#u64, 133696#u64, 37547#u64, 47482#u64, 0#u64
      ],
    Array.make 11#usize [
      7#u64, 5#u64, 2#u64, 6914361#u64, 290183#u64, 228847938#u64, 9604308#u64,
      75614#u64, 47349#u64, 0#u64, 0#u64
      ],
    Array.make 11#usize [
      9#u64, 3#u64, 4#u64, 331530539#u64, 13913699#u64, 2275976990#u64,
      95518373#u64, 41236#u64, 10624#u64, 12182#u64, 0#u64
      ],
    Array.make 11#usize [
      10#u64, 4#u64, 4#u64, 359144495#u64, 15072604#u64, 2242274919#u64,
      94103962#u64, 41652#u64, 10773#u64, 12274#u64, 9964#u64
      ],
    Array.make 11#usize [
      10#u64, 7#u64, 3#u64, 9143046#u64, 383717#u64, 29940486#u64, 1256545#u64,
      231703#u64, 112519#u64, 77815#u64, 0#u64
      ],
    Array.make 11#usize [
      13#u64, 7#u64, 3#u64, 9110431#u64, 382348#u64, 950724566#u64,
      39900080#u64, 36569#u64, 13656#u64, 9643#u64, 0#u64
      ],
    Array.make 11#usize [
      13#u64, 9#u64, 3#u64, 3477837#u64, 145959#u64, 73927125#u64, 3102580#u64,
      102366#u64, 48275#u64, 33213#u64, 0#u64
      ],
    Array.make 11#usize [
      19#u64, 13#u64, 3#u64, 376105#u64, 15785#u64, 254287566#u64,
      10671960#u64, 33002#u64, 14348#u64, 9865#u64, 0#u64
      ],
    Array.make 11#usize [
      25#u64, 17#u64, 3#u64, 31224#u64, 1311#u64, 607724451#u64, 25505026#u64,
      14840#u64, 5904#u64, 4183#u64, 0#u64
      ]
    ]

/-- [pingo::ramp::{pingo::ramp::Ramp}::new]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.new_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option ramp.Ramp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let r ← Array.index_usize ramp.RAMP i
    let i1 ← Array.index_usize r 0#usize
    let i2 ← lift (UScalar.cast .U64 row.n)
    if i1 = i2
    then
      let i3 ← Array.index_usize r 1#usize
      let i4 ← lift (UScalar.cast .U64 row.active)
      if i3 = i4
      then
        let i5 ← row.n - row.active
        let i6 ← i5 + 1#usize
        let i7 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i6 row.active
        let lcm ←
          Array.index_usize
            (Array.make 10#usize [
              1#i64, 1#i64, 2#i64, 6#i64, 12#i64, 60#i64, 60#i64, 420#i64,
              840#i64, 2520#i64
              ]) i7
        let i8 ← Array.index_usize r 3#usize
        let i9 ← Array.index_usize r 4#usize
        let i10 ← params.L
        let i11 ← params.K
        let piece ← gauss.Shape.new (i8, 1#u64) (i9, 1#u64) i10 i11
        let i12 ← Array.index_usize r 5#usize
        let i13 ← Array.index_usize r 6#usize
        let i14 ← params.L
        let i15 ← params.K
        let noise ← gauss.Shape.new (i12, 1#u64) (i13, 1#u64) i14 i15
        ok (done (some
          { n := row.n, active := row.active, numbers := r, lcm, piece, noise }))
      else ok (cont iter1)
    else ok (cont iter1)

/-- [pingo::ramp::{pingo::ramp::Ramp}::new]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.new_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) :
  Result (Option ramp.Ramp)
  := do
  loop
    (fun iter1 => ramp.Ramp.new_loop.body row iter1)
    iter

/-- [pingo::ramp::{pingo::ramp::Ramp}::new]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.new (row : params.Row) : Result (Option ramp.Ramp) := do
  let s ← lift (Array.to_slice ramp.RAMP)
  let i := Slice.len s
  ramp.Ramp.new_loop { start := 0#usize, «end» := i } row

/-- [pingo::ramp::{pingo::ramp::Ramp}::scale]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.scale (self : ramp.Ramp) : Result Std.I64 := do
  self.lcm <<< ramp.GRID

/-- [pingo::ramp::{pingo::ramp::Ramp}::g]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.g (self : ramp.Ramp) : Result Std.Usize := do
  let i ← self.n - self.active
  i + 1#usize

/-- [pingo::ramp::{pingo::ramp::Ramp}::held]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.held (self : ramp.Ramp) : Result Std.Usize := do
  let i ← self.n - 1#usize
  let i1 ← ramp.Ramp.g self
  let i2 ← i1 - 1#usize
  params.choose i i2

/-- [pingo::ramp::subsets_in]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.subsets_in_loop0.body
  (iter : core.ops.range.Range Std.Usize) (pick : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pick)
  | some a => let pick1 ← alloc.vec.Vec.push pick a
              ok (cont (iter1, pick1))

/-- [pingo::ramp::subsets_in]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.subsets_in_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, pick1) => ramp.subsets_in_loop0.body iter1 pick1)
    (iter, pick)

/-- [pingo::ramp::subsets_in]: loop body 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.subsets_in_loop1_loop0.body
  (pick : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick a
    let i1 ← 1#u64 <<< i
    let s1 ← lift (s ||| i1)
    ok (cont (iter1, s1))

/-- [pingo::ramp::subsets_in]: loop 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.subsets_in_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : alloc.vec.Vec Std.Usize)
  (s : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, s1) => ramp.subsets_in_loop1_loop0.body pick iter1 s1)
    (iter, s)

/-- [pingo::ramp::subsets_in]: loop body 3:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.subsets_in_loop1_loop1.body
  (n : Std.Usize) (count : Std.Usize) (pick : alloc.vec.Vec Std.Usize)
  (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if a > 0#usize
  then
    let i ← a - 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick i
    let i2 ← n - count
    let i3 ← i2 + a
    let i4 ← i3 - 1#usize
    if i1 = i4
    then let a1 ← a - 1#usize
         ok (cont a1)
    else ok (done a)
  else ok (done a)

/-- [pingo::ramp::subsets_in]: loop 3:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.subsets_in_loop1_loop1
  (n : Std.Usize) (count : Std.Usize) (pick : alloc.vec.Vec Std.Usize)
  (a : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun a1 => ramp.subsets_in_loop1_loop1.body n count pick a1)
    a

/-- [pingo::ramp::subsets_in]: loop body 4:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.subsets_in_loop1_loop2.body
  (iter : core.ops.range.Range Std.Usize) (pick : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pick)
  | some b =>
    let i ← b - 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick i
    let next ← i1 + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick b
    let pick1 := index_mut_back next
    ok (cont (iter1, pick1))

/-- [pingo::ramp::subsets_in]: loop 4:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.subsets_in_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (pick : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, pick1) => ramp.subsets_in_loop1_loop2.body iter1 pick1)
    (iter, pick)

/-- [pingo::ramp::subsets_in]: loop body 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.subsets_in_loop1.body
  (n : Std.Usize) (count : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (pick : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.Usize))
    (alloc.vec.Vec Std.U64))
  := do
  let s ←
    ramp.subsets_in_loop1_loop0 { start := 0#usize, «end» := count } pick 0#u64
  let out1 ← alloc.vec.Vec.push out s
  let a ← ramp.subsets_in_loop1_loop1 n count pick count
  if a = 0#usize
  then ok (done out1)
  else
    let i ← a - 1#usize
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick i
    let i2 ← i1 + 1#usize
    let pick1 := index_mut_back i2
    let pick2 ←
      ramp.subsets_in_loop1_loop2 { start := a, «end» := count } pick1
    ok (cont (out1, pick2))

/-- [pingo::ramp::subsets_in]: loop 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.subsets_in_loop1
  (n : Std.Usize) (count : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (pick : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (out1, pick1) => ramp.subsets_in_loop1.body n count out1 pick1)
    (out, pick)

/-- [pingo::ramp::subsets_in]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.subsets_in
  (n : Std.Usize) (count : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let pick := alloc.vec.Vec.with_capacity Std.Usize count
  let pick1 ← ramp.subsets_in_loop0 { start := 0#usize, «end» := count } pick
  ramp.subsets_in_loop1 n count out pick1

/-- [pingo::ramp::try_subsets]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.try_subsets
  (n : Std.Usize) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let i ← params.choose n count
  let r ← memory.space Std.U64 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← ramp.subsets_in n count val
    ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual

/-- [pingo::ramp::{pingo::ramp::Ramp}::holders]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.holders
  (self : ramp.Ramp) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let i ← ramp.Ramp.g self
  ramp.try_subsets self.n i

/-- [pingo::ramp::root]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.root
  (sid : Array Std.U8 64#usize) (group : Std.U64) :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 114#u8, 111#u8, 111#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice sid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U64.to_le_bytes group)
  let s2 ← lift (Array.to_slice a)
  mldsa.keccak.Xof.with x1 s2

/-- [pingo::ramp::drawn]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.drawn
  (s : gauss.Shape) (blocks : Slice (Array Std.U8 136#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i ← params.L
  let ((one, two), split_at_mut_back) ← core.slice.Slice.split_at_mut out i
  let (b, one1, two1) ← gauss.Shape.sample s blocks one two
  let b1 ← ct.open core.core.marker.CopyBool b
  let out1 := split_at_mut_back (one1, two1)
  ok (b1, out1)

/-- [pingo::ramp::sample]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.sample_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream1 : mldsa.keccak.Stream)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))))
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some b =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) v b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (stream2, s1) ← mldsa.keccak.Stream.squeeze stream1 s
    let a1 := to_slice_mut_back s1
    let v1 := index_mut_back a1
    let blocks1 := deref_mut_back v1
    ok (cont (iter1, stream2, blocks1))

/-- [pingo::ramp::sample]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.sample_loop
  (iter : core.ops.range.Range Std.Usize) (stream1 : mldsa.keccak.Stream)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, stream2, blocks1) => ramp.sample_loop.body iter1 stream2
      blocks1)
    (iter, stream1, blocks)

/-- [pingo::ramp::sample]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.sample
  (s : gauss.Shape) (label : Slice Std.U8) (salt : Array Std.U8 64#usize)
  (set : Std.U64) (root : Array Std.U8 64#usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s1 ← lift (Array.to_slice salt)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U64.to_le_bytes set)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice root)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let stream1 ← mldsa.keccak.Xof.finish x3
  let a1 := Array.repeat 136#usize 0#u8
  let i ← gauss.Shape.blocks s
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a1
      i
  let blocks ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks
  let i1 := alloc.vec.Vec.len v1
  let blocks1 ←
    ramp.sample_loop { start := 0#usize, «end» := i1 } stream1 blocks
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks1
  let s4 := alloc.vec.Vec.deref v2
  ramp.drawn s s4 out

/-- [pingo::ramp::{pingo::ramp::Ramp}::noise]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.impl.noise
  (self : ramp.Ramp) (salt : Array Std.U8 64#usize) (group : Std.U64)
  (root : Array Std.U8 64#usize) (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 110#u8, 111#u8, 105#u8, 115#u8, 101#u8
        ]))
  ramp.sample self.noise s salt group root out

/-- [pingo::ramp::{pingo::ramp::Ramp}::groups]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.groups
  (self : ramp.Ramp) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let i ← Array.index_usize self.numbers 2#usize
  let i1 ← lift (UScalar.cast .Usize i)
  ramp.try_subsets self.n i1

/-- [pingo::ramp::{pingo::ramp::Ramp}::weight]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.weight_loop.body
  (k : Std.Usize) (g : Std.Usize) (size : Std.Usize) (beta : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    if a < k
    then
      let i ← size - 1#usize
      let i1 ← i - a
      let i2 ← g - k
      if i1 <= i2
      then
        let i3 ← k - 1#usize
        let i4 ← params.choose i3 a
        let i5 ← g - k
        let i6 ← size - 1#usize
        let i7 ← i6 - a
        let i8 ← params.choose i5 i7
        let count ← i4 * i8
        let i9 ← Slice.index_usize beta a
        let i10 ← lift (UScalar.cast .U64 count)
        let i11 ← i9 * i10
        let i12 ← lift (UScalar.hcast .I64 i11)
        let out1 ← out + i12
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [pingo::ramp::{pingo::ramp::Ramp}::weight]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.weight_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (g : Std.Usize)
  (size : Std.Usize) (beta : Slice Std.U64) (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.weight_loop.body k g size beta iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::weight]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.weight (self : ramp.Ramp) (k : Std.Usize) : Result Std.I64 := do
  let g ← ramp.Ramp.g self
  let i ← Array.index_usize self.numbers 2#usize
  let size ← lift (UScalar.cast .Usize i)
  let beta ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) self.numbers
      { start := 7#usize }
  ramp.Ramp.weight_loop { start := 0#usize, «end» := size } k g size beta 0#i64

/-- [pingo::ramp::WEIGHT]
    Source: 'glaze/shared/src/ramp.rs' -/
@[global_simps, irreducible] def _root_.pingo.ramp.WEIGHT : Std.U32 := 20#u32

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop body 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.finish_loop0_loop0.body
  (sums : Slice Std.I64) (k : Std.Usize) (part : Std.I64) (weight : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))) (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← k - 1#usize
    let i1 ← ramp.SIZE
    let i2 ← i * i1
    let i3 ← i2 + c
    let x ← Slice.index_usize sums i3
    let (v, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out
    let i4 ← c / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v i4
    let i5 ← c % 256#usize
    let i6 ← Array.index_usize a i5
    let i7 ← lift (core.num.I64.wrapping_mul part x)
    let i8 ← lift (core.num.I64.wrapping_add i6 i7)
    let ((v1, v2), deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out
    let i9 ← c / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v1 i9
    let i10 ← c % 256#usize
    let a2 ← Array.update a1 i10 i8
    let v3 := index_mut_back a2
    let out1 := deref_mut_back (v3, v2)
    let (_, v4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out1
    let i11 ← c / 256#usize
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v4 i11
    let i12 ← c % 256#usize
    let i13 ← Array.index_usize a3 i12
    let i14 ← lift (core.num.I64.wrapping_mul weight x)
    let i15 ← lift (core.num.I64.wrapping_add i13 i14)
    let ((v5, v6), deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out1
    let i16 ← c / 256#usize
    let (a4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v6 i16
    let i17 ← c % 256#usize
    let a5 ← Array.update a4 i17 i15
    let v7 := index_mut_back1 a5
    let z := deref_mut_back1 (v5, v7)
    ok (cont (iter1, z))

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.finish_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) (k : Std.Usize) (part : Std.I64)
  (weight : Std.I64) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.finish_loop0_loop0.body sums k part weight
      iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.finish_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U64 11#usize) (i2 : Std.I64)
  (s : gauss.Shape) (s1 : gauss.Shape) (sums : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))) (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i3 ← lift (UScalar.hcast .I64 k)
    let part ← i2 / i3
    let weight ←
      ramp.Ramp.weight
        {
          n := i,
          active := i1,
          numbers := a,
          lcm := i2,
          piece := s,
          noise := s1
        } k
    let i4 ← ramp.SIZE
    let out1 ←
      ramp.Ramp.finish_loop0_loop0 { start := 0#usize, «end» := i4 } sums out k
        part weight
    ok (cont (iter1, out1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U64 11#usize) (i2 : Std.I64) (s : gauss.Shape)
  (s1 : gauss.Shape) (sums : Slice Std.I64)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.finish_loop0.body i i1 a i2 s s1 sums iter1
      out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop body 4:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.finish_loop1_loop0_loop0.body
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (m : Std.Usize) (weight : Std.I64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))) (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, v) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let i1 ← Array.index_usize a i
    let (_, v1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        (alloc.vec.Vec (Array Std.I32 256#usize)))) noises m
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v1 j
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_mul weight i3)
    let i5 ← lift (core.num.I64.wrapping_add i1 i4)
    let ((v2, v3), deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v3 j
    let a3 ← Array.update a2 i i5
    let v4 := index_mut_back a3
    let z := deref_mut_back (v2, v4)
    ok (cont (iter1, z))

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop 4:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.finish_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize))))
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) (m : Std.Usize)
  (weight : Std.I64) (j : Std.Usize) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.finish_loop1_loop0_loop0.body noises m
      weight j iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop body 3:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.finish_loop1_loop0.body
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (m : Std.Usize) (weight : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))) (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      ramp.Ramp.finish_loop1_loop0_loop0
        { start := 0#usize, «end» := 256#usize } noises out m weight j
    ok (cont (iter1, out1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop 3:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.finish_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize))))
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) (m : Std.Usize)
  (weight : Std.I64) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.finish_loop1_loop0.body noises m weight
      iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop body 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.finish_loop1.body
  (party : Std.Usize) (active : Std.U64)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (beta : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))) (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        (alloc.vec.Vec (Array Std.I32 256#usize)))) noises m
    let i1 ← i >>> party
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let (i3, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
          (alloc.vec.Vec (Array Std.I32 256#usize)))) noises m
      let i4 ← lift (i3 &&& active)
      let i5 ← core.num.U64.count_ones i4
      let i6 ← lift (UScalar.cast .Usize i5)
      let i7 ← i6 - 1#usize
      let i8 ← Slice.index_usize beta i7
      let weight ← lift (UScalar.hcast .I64 i8)
      let i9 ← params.L
      let i10 ← params.K
      let i11 ← i9 + i10
      let out1 ←
        ramp.Ramp.finish_loop1_loop0 { start := 0#usize, «end» := i11 } noises
          out m weight
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (party : Std.Usize)
  (active : Std.U64)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (beta : Slice Std.U64)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.finish_loop1.body party active noises beta
      iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop body 6:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.finish_loop2_loop0.body
  (i : Std.I64) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))) (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let (_, v) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.num.I64.wrapping_mul i i2)
    let i4 ← ramp.WEIGHT - 1#u32
    let i5 ← 1#i64 <<< i4
    let i6 ← lift (core.num.I64.wrapping_add i3 i5)
    let known ← i6 >>> ramp.WEIGHT
    let (v1, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v1 j
    let i7 ← Array.index_usize a1 i1
    let i8 ← lift (core.num.I64.wrapping_sub i7 known)
    let ((v2, v3), deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) out
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v3 j
    let a3 ← Array.update a2 i1 i8
    let v4 := index_mut_back a3
    let z := deref_mut_back (v2, v4)
    ok (cont (iter1, z))

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop 6:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.finish_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) (j : Std.Usize) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.finish_loop2_loop0.body i j iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop body 5:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.finish_loop2.body
  (i : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))) (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      ramp.Ramp.finish_loop2_loop0 { start := 0#usize, «end» := 256#usize } i
        out j
    ok (cont (iter1, out1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]: loop 5:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.finish_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (out : zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
  (alloc.vec.Vec (Array Std.I64 256#usize)))) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.finish_loop2.body i iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::finish]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.finish
  (self : ramp.Ramp) (party : Std.Usize) (active : Std.U64)
  (sums : Slice Std.I64)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) :
  Result (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let g ← ramp.Ramp.g self
  let beta ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) self.numbers
      { start := 7#usize }
  let a := Array.repeat 256#usize 0#i64
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i2
  let a1 := Array.repeat 256#usize 0#i64
  let i3 ← params.L
  let i4 ← params.K
  let i5 ← i3 + i4
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 i5
  let out ←
    zeroize.Zeroizing.new (Pair.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))) (v, v1)
  let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize g self.active
  let i7 ← i6 + 1#usize
  let out1 ←
    ramp.Ramp.finish_loop0 { start := 1#usize, «end» := i7 } self.n self.active
      self.numbers self.lcm self.piece self.noise sums out
  let i8 := alloc.vec.Vec.len noises
  let out2 ←
    ramp.Ramp.finish_loop1 { start := 0#usize, «end» := i8 } party active
      noises beta out1
  let i9 ← params.L
  let i10 ← params.K
  let i11 ← i9 + i10
  ramp.Ramp.finish_loop2 { start := 0#usize, «end» := i11 } self.lcm out2

/-- [pingo::ramp::{pingo::ramp::Ramp}::width]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.width (self : ramp.Ramp) : Result Std.Usize := do
  let i ← ramp.Ramp.g self
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i self.active
  let i2 ← ramp.SIZE
  i1 * i2

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop body 3:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0.body
  («from» : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← Array.index_usize «from» i
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop 3:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («from» : Array Std.I32 256#usize)
  («to» : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, to1) => ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0.body
      «from» iter1 to1)
    (iter, «to»)

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop body 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.add_pieces_loop0_loop0_loop0.body
  (self : ramp.Ramp) (list : Slice Std.U64) (holders : Slice Std.U64)
  (j : Std.Usize) (m : Std.Usize) («from» : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a =>
    let i ← Slice.index_usize holders m
    let i1 ← Slice.index_usize list a
    let i2 ← lift (i &&& i1)
    let i3 ← core.num.U64.count_ones i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let «class» ← i4 - 1#usize
    let i5 ← ramp.Ramp.width self
    let i6 ← a * i5
    let i7 ← ramp.SIZE
    let i8 ← «class» * i7
    let i9 ← i6 + i8
    let i10 ← 256#usize * j
    let «at» ← i9 + i10
    let i11 ← «at» + 256#usize
    let («to», index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) sums
        { start := «at», «end» := i11 }
    let to1 ←
      ramp.Ramp.add_pieces_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 256#usize } «from» «to»
    let sums1 := index_mut_back to1
    ok (cont (iter1, sums1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.add_pieces_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ramp.Ramp)
  (list : Slice Std.U64) (holders : Slice Std.U64) (sums : Slice Std.I64)
  (j : Std.Usize) (m : Std.Usize) («from» : Array Std.I32 256#usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => ramp.Ramp.add_pieces_loop0_loop0_loop0.body self
      list holders j m «from» iter1 sums1)
    (iter, sums)

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop body 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.add_pieces_loop0_loop0.body
  (self : ramp.Ramp) (list : Slice Std.U64) (holders : Slice Std.U64)
  (pieces : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some m =>
    let i ← params.L
    let i1 ← params.K
    let i2 ← i + i1
    let i3 ← i2 * m
    let i4 ← i3 + j
    let «from» ← Slice.index_usize pieces i4
    let i5 := Slice.len list
    let sums1 ←
      ramp.Ramp.add_pieces_loop0_loop0_loop0 { start := 0#usize, «end» := i5 }
        self list holders sums j m «from»
    ok (cont (iter1, sums1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.add_pieces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ramp.Ramp)
  (list : Slice Std.U64) (holders : Slice Std.U64)
  (pieces : Slice (Array Std.I32 256#usize)) (sums : Slice Std.I64)
  (j : Std.Usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => ramp.Ramp.add_pieces_loop0_loop0.body self list
      holders pieces j iter1 sums1)
    (iter, sums)

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.add_pieces_loop0.body
  (self : ramp.Ramp) (list : Slice Std.U64) (holders : Slice Std.U64)
  (pieces : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let i := Slice.len holders
    let sums1 ←
      ramp.Ramp.add_pieces_loop0_loop0 { start := 0#usize, «end» := i } self
        list holders pieces sums j
    ok (cont (iter1, sums1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.add_pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ramp.Ramp)
  (list : Slice Std.U64) (holders : Slice Std.U64)
  (pieces : Slice (Array Std.I32 256#usize)) (sums : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => ramp.Ramp.add_pieces_loop0.body self list holders
      pieces iter1 sums1)
    (iter, sums)

/-- [pingo::ramp::{pingo::ramp::Ramp}::add_pieces]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.add_pieces
  (self : ramp.Ramp) (list : Slice Std.U64) (holders : Slice Std.U64)
  (pieces : Slice (Array Std.I32 256#usize)) (sums : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  ramp.Ramp.add_pieces_loop0 { start := 0#usize, «end» := i2 } self list
    holders pieces sums

/-- [pingo::ramp::squeeze]: loop body 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.squeeze_loop0_loop0_loop0.body
  (count : Std.Usize) (b : Std.Usize) (words : Slice (Array Std.U64 4#usize))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    136#usize))) (Slice (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some w =>
    let i ← l * count
    let i1 ← i + b
    let (a, index_mut_back) ← Slice.index_mut_usize blocks i1
    let i2 ← 8#usize * w
    let i3 ← 8#usize * w
    let i4 ← i3 + 8#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i2, «end» := i4 }
    let a1 ← Slice.index_usize words w
    let i5 ← Array.index_usize a1 l
    let a2 ← lift (core.num.U64.to_le_bytes i5)
    let s1 ← lift (Array.to_slice a2)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a3 := index_mut_back1 s2
    let s3 := index_mut_back a3
    ok (cont (iter1, s3))

/-- [pingo::ramp::squeeze]: loop 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.squeeze_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) (b : Std.Usize)
  (words : Slice (Array Std.U64 4#usize)) (l : Std.Usize) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, blocks1) => ramp.squeeze_loop0_loop0_loop0.body count b words
      l iter1 blocks1)
    (iter, blocks)

/-- [pingo::ramp::squeeze]: loop body 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.squeeze_loop0_loop0.body
  (count : Std.Usize) (b : Std.Usize) (words : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    136#usize))) (Slice (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some l =>
    let blocks1 ←
      ramp.squeeze_loop0_loop0_loop0
        { start := 0#usize, «end» := stream.WORDS } count blocks b words l
    ok (cont (iter1, blocks1))

/-- [pingo::ramp::squeeze]: loop 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.squeeze_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) (b : Std.Usize)
  (words : Slice (Array Std.U64 4#usize)) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, blocks1) => ramp.squeeze_loop0_loop0.body count b words iter1
      blocks1)
    (iter, blocks)

/-- [pingo::ramp::squeeze]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.squeeze_loop0.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (four : stream.Four) (blocks : Slice (Array Std.U8 136#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four × (Slice
    (Array Std.U8 136#usize))) (stream.Four × (Slice (Array Std.U8
    136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, blocks))
  | some b =>
    let (words, four1) ← stream.Four.block four
    let blocks1 ←
      ramp.squeeze_loop0_loop0 { start := 0#usize, «end» := stream.LANES }
        count blocks b words
    ok (cont (iter1, four1, blocks1))

/-- [pingo::ramp::squeeze]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.squeeze_loop0
  (iter : core.ops.range.Range Std.Usize) (four : stream.Four)
  (count : Std.Usize) (blocks : Slice (Array Std.U8 136#usize)) :
  Result (stream.Four × (Slice (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, four1, blocks1) => ramp.squeeze_loop0.body count iter1 four1
      blocks1)
    (iter, four, blocks)

/-- [pingo::ramp::squeeze]:
    Source: 'glaze/shared/src/ramp.rs' -/
@[reducible]
def _root_.pingo.ramp.squeeze
  (four : stream.Four) (count : Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (stream.Four × (Slice (Array Std.U8 136#usize)))
  := do
  ramp.squeeze_loop0 { start := 0#usize, «end» := count } four count blocks

/-- [pingo::ramp::lay]: loop body 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.lay_loop0_loop0.body
  (salt : Array Std.U8 64#usize) (root : Array Std.U8 64#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (first : Std.U64) (second : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second))
  | some b =>
    let i1 ← 8#usize * i
    let i2 ← i1 + b
    let i3 ← Array.index_usize salt i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← 8#usize * b
    let i6 ← i4 <<< i5
    let first1 ← lift (first ||| i6)
    let i7 ← 8#usize * i
    let i8 ← i7 + b
    let i9 ← Array.index_usize root i8
    let i10 ← lift (UScalar.cast .U64 i9)
    let i11 ← 8#usize * b
    let i12 ← i10 <<< i11
    let second1 ← lift (second ||| i12)
    ok (cont (iter1, first1, second1))

/-- [pingo::ramp::lay]: loop 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.lay_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (salt : Array Std.U8 64#usize)
  (root : Array Std.U8 64#usize) (i : Std.Usize) (first : Std.U64)
  (second : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, first1, second1) => ramp.lay_loop0_loop0.body salt root i
      iter1 first1 second1)
    (iter, first, second)

/-- [pingo::ramp::lay]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.lay_loop0.body
  (l : Std.Usize) (salt : Array Std.U8 64#usize) (root : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U64 4#usize) 17#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 17#usize)) (Array (Array Std.U64 4#usize) 17#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some i =>
    let (first, second) ←
      ramp.lay_loop0_loop0 { start := 0#usize, «end» := 8#usize } salt root i
        0#u64 0#u64
    let (a, index_mut_back) ← Array.index_mut_usize input i
    let a1 ← Array.update a l first
    let i1 ← 9#usize + i
    let input1 := index_mut_back a1
    let (a2, index_mut_back1) ← Array.index_mut_usize input1 i1
    let a3 ← Array.update a2 l second
    let a4 := index_mut_back1 a3
    ok (cont (iter1, a4))

/-- [pingo::ramp::lay]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.lay_loop0
  (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U64 4#usize) 17#usize) (l : Std.Usize)
  (salt : Array Std.U8 64#usize) (root : Array Std.U8 64#usize) :
  Result (Array (Array Std.U64 4#usize) 17#usize)
  := do
  loop
    (fun (iter1, input1) => ramp.lay_loop0.body l salt root iter1 input1)
    (iter, input)

/-- [pingo::ramp::lay]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.lay
  (input : Array (Array Std.U64 4#usize) 17#usize) (l : Std.Usize)
  (salt : Array Std.U8 64#usize) (set : Std.U64) (root : Array Std.U8 64#usize)
  :
  Result (Array (Array Std.U64 4#usize) 17#usize)
  := do
  let input1 ←
    ramp.lay_loop0 { start := 0#usize, «end» := 8#usize } input l salt root
  let (a, index_mut_back) ← Array.index_mut_usize input1 8#usize
  let a1 ← Array.update a l set
  ok (index_mut_back a1)

/-- [pingo::ramp::{pingo::ramp::Ramp}::pieces]: loop body 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.pieces_loop0_loop0.body
  (i : Std.Usize) (sid : Array Std.U8 64#usize) (salt : Array Std.U8 64#usize)
  (holders : Slice Std.U64) (seeds1 : Slice Std.U8) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U64 4#usize) 17#usize))) (zeroize.Zeroizing (Array (Array
    Std.U64 4#usize) 17#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some l =>
    let m ← «from» + l
    let i1 ← Slice.index_usize holders m
    let x ← ramp.root sid i1
    let i2 ← 32#usize * m
    let i3 ← 32#usize * m
    let i4 ← i3 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds1 { start := i2, «end» := i4 }
    let x1 ← mldsa.keccak.Xof.with x s
    let a ← mldsa.keccak.Xof.digest64 x1
    let root ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        input
    let i5 ← 1#u64 <<< i
    let i6 ← i5 - 1#u64
    let i7 ← Slice.index_usize holders m
    let i8 ← lift (i6 ^^^ i7)
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let a3 ← ramp.lay a1 l salt i8 a2
    let input1 := deref_mut_back a3
    ok (cont (iter1, input1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::pieces]: loop 1:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.pieces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sid : Array Std.U8 64#usize) (salt : Array Std.U8 64#usize)
  (holders : Slice Std.U64) (seeds1 : Slice Std.U8)
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  («from» : Std.Usize) :
  Result (zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  := do
  loop
    (fun (iter1, input1) => ramp.Ramp.pieces_loop0_loop0.body i sid salt
      holders seeds1 «from» iter1 input1)
    (iter, input)

/-- [pingo::ramp::{pingo::ramp::Ramp}::pieces]: loop body 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.pieces_loop0_loop1.body
  (s : gauss.Shape)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (count : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × Bool) ((Slice (Array Std.I32 256#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some l =>
    let i ← params.L
    let i1 ← params.K
    let i2 ← i + i1
    let i3 ← «from» + l
    let i4 ← i2 * i3
    let i5 ← params.L
    let i6 ← params.K
    let i7 ← i5 + i6
    let i8 ← «from» + l
    let i9 ← i8 + 1#usize
    let i10 ← i7 * i9
    let («to», index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I32 256#usize))
        out { start := i4, «end» := i10 }
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let i11 ← l * count
    let i12 ← l + 1#usize
    let i13 ← i12 * count
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 136#usize)) v { start := i11, «end» := i13 }
    let (b, to1) ← ramp.drawn s s1 «to»
    let out1 := index_mut_back to1
    ok (cont (iter1, out1, good && b))

/-- [pingo::ramp::{pingo::ramp::Ramp}::pieces]: loop 2:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.pieces_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (s : gauss.Shape)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : Slice (Array Std.I32 256#usize)) (count : Std.Usize) (good : Bool)
  («from» : Std.Usize) :
  Result ((Slice (Array Std.I32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => ramp.Ramp.pieces_loop0_loop1.body s blocks
      count «from» iter1 out1 good1)
    (iter, out, good)

/-- [pingo::ramp::{pingo::ramp::Ramp}::pieces]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.pieces_loop0.body
  (i : Std.Usize) (s : gauss.Shape) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (holders : Slice Std.U64)
  (seeds1 : Slice Std.U8) (label : stream.Label) (count : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : Slice (Array Std.I32 256#usize)) (good : Bool)
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize)) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
    × (Slice (Array Std.I32 256#usize)) × Bool × (zeroize.Zeroizing (Array
    (Array Std.U64 4#usize) 17#usize))) (Bool × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize))) × (Slice (Array Std.I32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (good, blocks, out))
  | some «from» =>
    let i1 := Slice.len holders
    let i2 ← i1 - «from»
    let used ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize stream.LANES i2
    let input1 ←
      ramp.Ramp.pieces_loop0_loop0 { start := 0#usize, «end» := used } i sid
        salt holders seeds1 input «from»
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        input1
    let f ← stream.Four.labelled label a
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (_, s2) ← ramp.squeeze f count s1
    let v1 := deref_mut_back1 s2
    let blocks1 := deref_mut_back v1
    let (out1, good1) ←
      ramp.Ramp.pieces_loop0_loop1 { start := 0#usize, «end» := used } s
        blocks1 out count good «from»
    ok (cont (iter1, blocks1, out1, good1, input1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::pieces]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.pieces_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (i : Std.Usize) (s : gauss.Shape) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (holders : Slice Std.U64)
  (seeds1 : Slice Std.U8)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : Slice (Array Std.I32 256#usize)) (label : stream.Label)
  (count : Std.Usize) (good : Bool)
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize)) :
  Result (Bool × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) ×
    (Slice (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, blocks1, out1, good1, input1) => ramp.Ramp.pieces_loop0.body i
      s sid salt holders seeds1 label count iter1 blocks1 out1 good1 input1)
    (iter, blocks, out, good, input)

/-- [pingo::ramp::{pingo::ramp::Ramp}::pieces]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.pieces
  (self : ramp.Ramp) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (holders : Slice Std.U64)
  (seeds1 : Slice Std.U8)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) ×
    (Slice (Array Std.I32 256#usize)))
  := do
  let label ← stream.Label.new (Rust.toStr "pingo/key-piece")
  let count ← gauss.Shape.blocks self.piece
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 17#usize a
  let input ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 17#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) a1
  let i := Slice.len holders
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := i } stream.LANES
  ramp.Ramp.pieces_loop0 iter self.n self.piece sid salt holders seeds1 blocks
    out label count true input

/-- [pingo::ramp::{pingo::ramp::Ramp}::lanes]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.lanes
  (self : ramp.Ramp) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    136#usize))) Abort)
  := do
  let i ← gauss.Shape.blocks self.piece
  let i1 ← stream.LANES * i
  let a := Array.repeat 136#usize 0#u8
  memory.room (core.clone.CloneArray 136#usize core.clone.CloneU8)
    (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
    U8.Insts.ZeroizeDefaultIsZeroes)) i1 a

/-- [pingo::ramp::{pingo::ramp::Ramp}::bytes]: loop body 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.Ramp.bytes_loop.body
  (self : ramp.Ramp) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 88#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    88#usize)) (Array Std.U8 88#usize))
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
    let i4 ← Array.index_usize self.numbers i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [pingo::ramp::{pingo::ramp::Ramp}::bytes]: loop 0:
    Source: 'glaze/shared/src/ramp.rs' -/
@[rust_loop]
def _root_.pingo.ramp.Ramp.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : ramp.Ramp)
  (out : Array Std.U8 88#usize) :
  Result (Array Std.U8 88#usize)
  := do
  loop
    (fun (iter1, out1) => ramp.Ramp.bytes_loop.body self iter1 out1)
    (iter, out)

/-- [pingo::ramp::{pingo::ramp::Ramp}::bytes]:
    Source: 'glaze/shared/src/ramp.rs' -/
def _root_.pingo.ramp.Ramp.bytes (self : ramp.Ramp) : Result (Array Std.U8 88#usize) := do
  let out := Array.repeat 88#usize 0#u8
  ramp.Ramp.bytes_loop { start := 0#usize, «end» := 11#usize } self out

end pingo
