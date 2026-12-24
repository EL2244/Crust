-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Rule
import Rust.Frazil.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::sources::LABEL_BLOCKS]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible] def _root_.frazil.sources.LABEL_BLOCKS : Std.Usize := 26#usize

/-- [frazil::sources::LABELS]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible] def _root_.frazil.sources.LABELS : Std.Usize := 576#usize

/-- [frazil::sources::double_p]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.double_p_loop.body
  (factor : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out
        set
    let i1 ← seed_engine.large.mul i factor
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [frazil::sources::double_p]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.double_p_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (factor : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => sources.double_p_loop.body factor iter1 out1)
    (iter, out)

/-- [frazil::sources::double_p]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.double_p
  (out : alloc.vec.Vec Std.U64) (factor : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := alloc.vec.Vec.len out
  sources.double_p_loop { start := 0#usize, «end» := i } out factor

/-- [frazil::sources::part_p]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.part_p_loop.body
  (keys : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i ← 1#u32 <<< u
    let i1 ← seed_engine.large.phi i keys.me
    let out1 ← sources.double_p out i1
    ok (cont (iter1, out1))

/-- [frazil::sources::part_p]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.part_p_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => sources.part_p_loop.body keys iter1 out1)
    (iter, out)

/-- [frazil::sources::part_p]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.part_p
  (keys : seed_engine.keys.Keys) (first : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← «end» - first
  let i1 ← 1#usize <<< i
  let out := alloc.vec.Vec.with_capacity Std.U64 i1
  let out1 ← alloc.vec.Vec.push out 1#u64
  sources.part_p_loop { start := first, «end» } keys out1

/-- [frazil::sources::{frazil::sources::OverP}::new]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.OverP.new
  (keys : seed_engine.keys.Keys) : Result sources.OverP := do
  let half ← keys.terms.n / 2#usize
  let v ← sources.part_p keys 0#usize half
  let v1 ← sources.part_p keys half keys.terms.n
  ok { half, parts := (Array.make 2#usize [ v, v1 ]) }

/-- [frazil::sources::double_q]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.double_q_loop.body
  (factor : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
        set
    let i1 ← mldsa.ring.mul i factor
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [frazil::sources::double_q]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.double_q_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (factor : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sources.double_q_loop.body factor iter1 out1)
    (iter, out)

/-- [frazil::sources::double_q]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.double_q
  (out : alloc.vec.Vec Std.U32) (factor : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := alloc.vec.Vec.len out
  sources.double_q_loop { start := 0#usize, «end» := i } out factor

/-- [frazil::sources::part_q]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.part_q_loop.body
  (keys : seed_engine.keys.Keys) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i ← 1#u32 <<< u
    let i1 ← seed_engine.fq.phi_at i keys.me s
    let out1 ← sources.double_q out i1
    ok (cont (iter1, out1))

/-- [frazil::sources::part_q]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.part_q_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (s : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sources.part_q_loop.body keys s iter1 out1)
    (iter, out)

/-- [frazil::sources::part_q]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.part_q
  (keys : seed_engine.keys.Keys) (s : Std.Usize) (first : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← «end» - first
  let i1 ← 1#usize <<< i
  let out := alloc.vec.Vec.with_capacity Std.U32 i1
  let out1 ← alloc.vec.Vec.push out 1#u32
  sources.part_q_loop { start := first, «end» } keys s out1

/-- [frazil::sources::{frazil::sources::OverQ}::new]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.OverQ.new
  (keys : seed_engine.keys.Keys) (s : Std.Usize) : Result sources.OverQ := do
  let half ← keys.terms.n / 2#usize
  let v ← sources.part_q keys s 0#usize half
  let v1 ← sources.part_q keys s half keys.terms.n
  ok { half, parts := (Array.make 2#usize [ v, v1 ]) }

/-- [frazil::sources::{frazil::sources::OverQ}::of]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.OverQ.of
  (self : sources.OverQ) (set : Std.U32) : Result Std.U32 := do
  let v ← Array.index_usize self.parts 0#usize
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let i3 ← lift (i &&& i2)
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i3
  let v1 ← Array.index_usize self.parts 1#usize
  let i5 ← lift (UScalar.cast .Usize set)
  let i6 ← i5 >>> self.half
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i6
  mldsa.ring.mul i4 i7

/-- [frazil::sources::ROOM]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible] def _root_.frazil.sources.ROOM : Std.Usize := 4352#usize

/-- [frazil::sources::attempt]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.attempt (index : Std.Usize) : Result Std.Usize := do
  sources.ROOM * index

/-- [frazil::sources::kit]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.kit (index : Std.Usize) : Result Std.Usize := do
  let i ← 1#usize <<< 20#i32
  let i1 ← i + index
  sources.ROOM * i1

/-- [frazil::sources::step]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.step (i : Std.Usize) : Result Std.Usize := do
  let i1 ← 3#usize <<< 20#i32
  let i2 ← sources.ROOM * i1
  let i3 ← sources.LABEL_BLOCKS * i
  i2 + i3

/-- [frazil::sources::R_COIN]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible] def _root_.frazil.sources.R_COIN : Std.Usize := 384#usize

/-- [frazil::sources::name]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.name
  (rid : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice rid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  seed_engine.hash.digest (Rust.toStr "frazil/pieces") s1

/-- [frazil::sources::{frazil::sources::OverP}::of]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.OverP.of
  (self : sources.OverP) (set : Std.U32) : Result Std.U64 := do
  let v ← Array.index_usize self.parts 0#usize
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let i3 ← lift (i &&& i2)
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
  let v1 ← Array.index_usize self.parts 1#usize
  let i5 ← lift (UScalar.cast .Usize set)
  let i6 ← i5 >>> self.half
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i6
  seed_engine.large.mul i4 i7

/-- [frazil::sources::refused]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.refused_loop.body
  (x : Slice Std.U64) (room : Std.U64) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_sub i2 room)
    let i4 ← lift (~~~ i3)
    let i5 ← lift (i1 &&& i4)
    let over1 ← lift («over» ||| i5)
    ok (cont (iter1, over1))

/-- [frazil::sources::refused]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.refused_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (room : Std.U64)
  («over» : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => sources.refused_loop.body x room iter1 over1)
    (iter, «over»)

/-- [frazil::sources::refused]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.refused (x : Slice Std.U64) (room : Std.U64) : Result Bool := do
  let i := Slice.len x
  let «over» ← sources.refused_loop { start := 0#usize, «end» := i } x room 0#u64
  let i1 ← «over» >>> 63#i32
  let i2 ← ct.open core.marker.CopyU64 i1
  ok (i2 = 1#u64)

/-- [frazil::sources::mend]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.mend_loop.body
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (block : Std.Usize)
  (room : Std.U64) (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let b ← ct.open core.core.marker.CopyBool (i1 >= room)
    if b
    then
      let i2 ← 4#usize * block
      let i3 ← 2#usize * i
      let i4 ← i2 + i3
      let i5 ← seed_engine.pieces.Pieces.spare_under pieces «at» i4 room
      let s ← Slice.update x i i5
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [frazil::sources::mend]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.mend_loop
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (block : Std.Usize) (x : Slice Std.U64) (room : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => sources.mend_loop.body pieces «at» block room iter1 x1)
    (iter, x)

/-- [frazil::sources::mend]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.mend
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (block : Std.Usize)
  (x : Slice Std.U64) (room : Std.U64) :
  Result (Slice Std.U64)
  := do
  let b ← sources.refused x room
  let i ← if b
          then ok (Slice.len x)
          else ok 0#usize
  sources.mend_loop { start := 0#usize, «end» := i } pieces «at» block x room

/-- [frazil::sources::GAMMA]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible] def _root_.frazil.sources.GAMMA : Std.Usize := 448#usize

/-- [frazil::sources::R]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible] def _root_.frazil.sources.R : Std.Usize := 320#usize

/-- [frazil::sources::form]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.form
  (keys : seed_engine.keys.Keys) («at» : Std.Usize) (set : Std.U32) :
  Result Std.U32
  := do
  let s ← seed_engine.keys.Keys.signed keys
  let b ← core.slice.Slice.is_empty s
  if b
  then ok set
  else let s1 ← seed_engine.keys.Keys.signed keys
       Slice.index_usize s1 «at»

/-- [frazil::sources::seed]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.seed (index : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← sources.kit index
  let i2 ← i1 + 1#usize
  let i3 ← 4#usize * i
  i2 + i3

/-- [frazil::sources::fold]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.fold_loop.body
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some i =>
    let i1 ← Slice.index_usize totals i
    let i2 ← seed_engine.large.reduce_long i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let s ← Slice.update totals i i3
    ok (cont (iter1, s))

/-- [frazil::sources::fold]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.fold_loop
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, totals1) => sources.fold_loop.body iter1 totals1)
    (iter, totals)

/-- [frazil::sources::fold]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.fold (totals : Slice Std.U128) : Result (Slice Std.U128) := do
  let i := Slice.len totals
  sources.fold_loop { start := 0#usize, «end» := i } totals

/-- [frazil::sources::add_six]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.add_six_loop.body
  (part : Slice Std.U64) (weight : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some c =>
    let i ← Slice.index_usize into c
    let i1 ← Slice.index_usize part c
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← lift (core.num.U128.wrapping_mul i2 weight)
    let i4 ← lift (core.num.U128.wrapping_add i i3)
    let into1 ← Slice.update into c i4
    let i5 ← 6#usize + c
    let i6 ← Slice.index_usize into1 i5
    let i7 ← Slice.index_usize part c
    let i8 ← lift (UScalar.cast .U128 i7)
    let i9 ← lift (core.num.U128.wrapping_add i6 i8)
    let i10 ← 6#usize + c
    let s ← Slice.update into1 i10 i9
    ok (cont (iter1, s))

/-- [frazil::sources::add_six]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.add_six_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U128)
  (part : Slice Std.U64) (weight : Std.U128) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, into1) => sources.add_six_loop.body part weight iter1 into1)
    (iter, into)

/-- [frazil::sources::add_six]:
    Source: 'frazil/src/sources.rs' -/
@[reducible]
def _root_.frazil.sources.add_six
  (into : Slice Std.U128) (part : Slice Std.U64) (weight : Std.U128) :
  Result (Slice Std.U128)
  := do
  sources.add_six_loop { start := 0#usize, «end» := 6#usize } into part weight

/-- [frazil::sources::gives]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.gives
  (keys : seed_engine.keys.Keys) (want : sources.Want) (set : Std.U32)
  (without : Std.U64) :
  Result Bool
  := do
  let i ← rule.ALL_SETS
  let b ← rule.holds without i
  if b
  then let i1 ← lift (want.owner &&& set)
       ok (i1 = 0#u32)
  else
    if want.owner = 0#u32
    then let i1 ← lift (want.owner &&& set)
         ok (i1 = 0#u32)
    else
      let i1 ← 1#u64 <<< keys.terms.f
      let i2 ← i1 - 1#u64
      let i3 ← i2 * 2#u64
      let i4 ← lift (UScalar.cast .U64 want.owner)
      let after ← i3 * i4
      let i5 ← after >>> keys.terms.n
      let i6 ← lift (after ||| i5)
      let i7 ← lift (UScalar.cast .U32 i6)
      let i8 ← 1#u32 <<< keys.terms.n
      let i9 ← i8 - 1#u32
      let i10 ← lift (i7 &&& i9)
      ok (i10 = set)

/-- [frazil::sources::add_p]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.add_p_loop.body
  (keys : seed_engine.keys.Keys) (p : Slice sources.Want) (set : Std.U32)
  (weight : Std.U64) (words : Slice Std.U64) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some i =>
    let w ← Slice.index_usize p i
    let b ← sources.gives keys w set without
    if b
    then
      let i1 ← 12#usize * i
      let i2 ← 12#usize * i
      let i3 ← i2 + 12#usize
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U128) totals
          { start := i1, «end» := i3 }
      let i4 ← 6#usize * i
      let i5 ← 6#usize * i
      let i6 ← i5 + 6#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
          { start := i4, «end» := i6 }
      let i7 ← lift (UScalar.cast .U128 weight)
      let s2 ← sources.add_six s s1 i7
      let totals1 := index_mut_back s2
      ok (cont (iter1, totals1))
    else ok (cont (iter1, totals))

/-- [frazil::sources::add_p]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.add_p_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (p : Slice sources.Want) (set : Std.U32) (weight : Std.U64)
  (words : Slice Std.U64) (totals : Slice Std.U128) (without : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, totals1) => sources.add_p_loop.body keys p set weight words
      without iter1 totals1)
    (iter, totals)

/-- [frazil::sources::add_p]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.add_p
  (keys : seed_engine.keys.Keys) (p : Slice sources.Want)
  (p1 : (Std.U32 × Std.U64)) (words : Slice Std.U64) (totals : Slice Std.U128)
  (without : Std.U64) :
  Result (Slice Std.U128)
  := do
  let (set, weight) := p1
  let i := Slice.len p
  sources.add_p_loop { start := 0#usize, «end» := i } keys p set weight words
    totals without

/-- [frazil::sources::strings]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.strings_loop0.body
  (part : Slice (Array Std.U8 8#usize)) (iter : core.ops.range.Range Std.Usize)
  (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let a ← Slice.index_usize part i
    let i1 ← lift (core.num.U64.from_le_bytes a)
    let s ← Slice.update words i i1
    ok (cont (iter1, s))

/-- [frazil::sources::strings]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.strings_loop0
  (iter : core.ops.range.Range Std.Usize) (part : Slice (Array Std.U8 8#usize))
  (words : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => sources.strings_loop0.body part iter1 words1)
    (iter, words)

/-- [frazil::sources::strings]: loop body 1:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.strings_loop1.body
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize)
  (p : Slice sources.Want) (iter : core.ops.range.Range Std.Usize)
  (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let w ← Slice.index_usize p i
    let i1 ← 6#usize * i
    let i2 ← 6#usize * i
    let i3 ← i2 + 6#usize
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
        { start := i1, «end» := i3 }
    let i4 ← seed_engine.large.ROOM
    let s1 ← sources.mend pieces «at» w.block s i4
    let words1 := index_mut_back s1
    ok (cont (iter1, words1))

/-- [frazil::sources::strings]: loop 1:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.strings_loop1
  (iter : core.ops.range.Range Std.Usize) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (p : Slice sources.Want) (words : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => sources.strings_loop1.body pieces «at» p iter1
      words1)
    (iter, words)

/-- [frazil::sources::strings]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.strings
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize)
  (p : Slice sources.Want) (part : Slice (Array Std.U8 8#usize))
  (words : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len words
  let words1 ←
    sources.strings_loop0 { start := 0#usize, «end» := i } part words
  let i1 ← seed_engine.large.ROOM
  let b ← sources.refused words1 i1
  let i2 ← if b
           then ok (Slice.len p)
           else ok 0#usize
  sources.strings_loop1 { start := 0#usize, «end» := i2 } pieces «at» p words1

/-- [frazil::sources::xor_into]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.xor_into_loop.body
  (part : Slice (Array Std.U8 8#usize)) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some w =>
    let a ← Slice.index_usize part w
    let i ← lift (core.num.U64.from_le_bytes a)
    let i1 ← Slice.index_usize into w
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update into w i2
    ok (cont (iter1, s))

/-- [frazil::sources::xor_into]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.xor_into_loop
  (iter : core.ops.range.Range Std.Usize) (part : Slice (Array Std.U8 8#usize))
  (into : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => sources.xor_into_loop.body part iter1 into1)
    (iter, into)

/-- [frazil::sources::xor_into]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.xor_into
  (sums : Slice Std.U64) («at» : Std.Usize)
  (part : Slice (Array Std.U8 8#usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len part
  let i1 ← «at» + i
  let (into, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) sums
      { start := «at», «end» := i1 }
  let i2 := Slice.len into
  let into1 ← sources.xor_into_loop { start := 0#usize, «end» := i2 } part into
  ok (index_mut_back into1)

/-- [frazil::sources::{frazil::sources::Rows}::put]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.Rows.put
  (self : sources.Rows) (weight : Std.Usize) («from» : Std.Usize)
  (part : Slice (Array Std.U8 8#usize)) :
  Result sources.Rows
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.sums
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let i ← lift (weight &&& 15#usize)
  let i1 ← self.row * i
  let i2 ← i1 + «from»
  let s1 ← sources.xor_into s i2 part
  if self.halves > 1#usize
  then
    let v1 := deref_mut_back1 s1
    let z := deref_mut_back v1
    let (v2, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
    let i3 ← weight >>> 4#i32
    let i4 ← 16#usize + i3
    let i5 ← self.row * i4
    let i6 ← i5 + «from»
    let s3 ← sources.xor_into s2 i6 part
    let v3 := deref_mut_back3 s3
    let z1 := deref_mut_back2 v3
    ok { self with sums := z1 }
  else
    let v1 := deref_mut_back1 s1
    let z := deref_mut_back v1
    ok { self with sums := z }

/-- [frazil::sources::{frazil::sources::OverE}::of]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.OverE.of
  (self : sources.OverE) (set : Std.U32) : Result Std.U8 := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← 1#usize <<< self.half
  let i2 ← i1 - 1#usize
  let low ← lift (i &&& i2)
  let i3 ← lift (UScalar.cast .Usize set)
  let high ← i3 >>> self.half
  let v ← Array.index_usize self.parts 0#usize
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v low
  let i5 ← lift (UScalar.cast .Usize i4)
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      256#usize)) self.product i5
  let v1 ← Array.index_usize self.parts 1#usize
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 high
  let i7 ← lift (UScalar.cast .Usize i6)
  Array.index_usize a i7

/-- [frazil::sources::{frazil::sources::Rows}::weigh]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.Rows.weigh_loop.body
  (v : alloc.vec.Vec sources.OverE) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some s =>
    let oe ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sources.OverE)
        v s
    let i ← sources.OverE.of oe set
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        s
    let v2 := index_mut_back i
    ok (cont (iter1, v2))

/-- [frazil::sources::{frazil::sources::Rows}::weigh]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.Rows.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec sources.OverE)
  (v1 : alloc.vec.Vec Std.U8) (set : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => sources.Rows.weigh_loop.body v set iter1 v2)
    (iter, v1)

/-- [frazil::sources::{frazil::sources::Rows}::weigh]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.Rows.weigh
  (self : sources.Rows) (set : Std.U32) : Result sources.Rows := do
  let i := alloc.vec.Vec.len self.small
  let v ←
    sources.Rows.weigh_loop { start := 0#usize, «end» := i } self.small
      self.weights set
  ok { self with weights := v }

/-- [frazil::sources::{frazil::sources::Rows}::add]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.Rows.add_loop.body
  (keys : seed_engine.keys.Keys) (k : Slice sources.Want) (set : Std.U32)
  (all : Slice (Array Std.U8 8#usize)) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : sources.Rows) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sources.Rows)
    sources.Rows)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let «from» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.groups g
    let i ← g + 1#usize
    let «to» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.groups i
    let w ← Slice.index_usize k «from»
    let b ← sources.gives keys w set without
    if b
    then
      let w1 ← Slice.index_usize k «from»
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          self.weights w1.slot
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← 4#usize * «from»
      let i4 ← 4#usize * «from»
      let i5 ← 4#usize * «to»
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.U8 8#usize))
          all { start := i4, «end» := i5 }
      let self1 ← sources.Rows.put self i2 i3 s
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [frazil::sources::{frazil::sources::Rows}::add]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.Rows.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : sources.Rows)
  (keys : seed_engine.keys.Keys) (k : Slice sources.Want) (set : Std.U32)
  (all : Slice (Array Std.U8 8#usize)) (without : Std.U64) :
  Result sources.Rows
  := do
  loop
    (fun (iter1, self1) => sources.Rows.add_loop.body keys k set all without
      iter1 self1)
    (iter, self)

/-- [frazil::sources::{frazil::sources::Rows}::add]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.Rows.add
  (self : sources.Rows) (keys : seed_engine.keys.Keys) (k : Slice sources.Want)
  (p : (Std.U32 × Std.U32)) (all : Slice (Array Std.U8 8#usize))
  (without : Std.U64) :
  Result sources.Rows
  := do
  let (set, signed) := p
  let self1 ← sources.Rows.weigh self signed
  let i := alloc.vec.Vec.len self1.groups
  let i1 ← i - 1#usize
  sources.Rows.add_loop { start := 0#usize, «end» := i1 } self1 keys k set all
    without

/-- [frazil::sources::join]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.join
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (first : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let len := alloc.vec.Vec.len out
  if len > 0#usize
  then
    let i ← len - 1#usize
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) out i
    let i2 ← len - 1#usize
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) out i2
    let i4 ← i1 + i3
    if i4 = first
    then
      let i5 ← len - 1#usize
      let ((i6, i7), index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (Std.Usize × Std.Usize)) out i5
      let i8 ← i7 + count
      ok (index_mut_back (i6, i8))
    else alloc.vec.Vec.push out (first, count)
  else alloc.vec.Vec.push out (first, count)

/-- [frazil::sources::runs]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.runs_loop0.body
  (k : Slice sources.Want) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let w ← Slice.index_usize k i
    let out1 ← sources.join out w.block 2#usize
    ok (cont (iter1, out1))

/-- [frazil::sources::runs]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.runs_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Slice sources.Want)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sources.runs_loop0.body k iter1 out1)
    (iter, out)

/-- [frazil::sources::runs]: loop body 1:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.runs_loop1.body
  (p : Slice sources.Want) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let w ← Slice.index_usize p i
    let out1 ← sources.join out w.block 3#usize
    ok (cont (iter1, out1))

/-- [frazil::sources::runs]: loop 1:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.runs_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Slice sources.Want)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sources.runs_loop1.body p iter1 out1)
    (iter, out)

/-- [frazil::sources::runs]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.runs
  (k : Slice sources.Want) (p : Slice sources.Want) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := Slice.len k
  let i1 := Slice.len p
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) i2
  let i3 := Slice.len k
  let out1 ← sources.runs_loop0 { start := 0#usize, «end» := i3 } k out
  let i4 := Slice.len p
  sources.runs_loop1 { start := 0#usize, «end» := i4 } p out1

/-- [frazil::sources::MOST]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible]
def _root_.frazil.sources.MOST : Result Std.Usize := 1#usize <<< 14#i32

/-- [frazil::sources::SPAN]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible]
def _root_.frazil.sources.SPAN : Result Std.Usize := sources.MOST

/-- [frazil::sources::gather]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.gather_loop.body
  (keys : seed_engine.keys.Keys) (without : Std.U64) (k : Slice sources.Want)
  (p : Slice sources.Want) (over_p : sources.OverP)
  (iter : core.ops.range.Range Std.Usize) (rows : sources.Rows)
  (totals : Slice Std.U128) (pieces : seed_engine.pieces.Pieces)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sources.Rows × (Slice
    Std.U128) × seed_engine.pieces.Pieces × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U64))) (sources.Rows × (Slice Std.U128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, totals))
  | some «at» =>
    let s ← seed_engine.pieces.Pieces.impl.sets pieces
    let set ← Slice.index_usize s «at»
    let i ← rule.SIGNED_FORM
    let b ← rule.holds without i
    let signed ← if b
                 then sources.form keys «at» set
                 else ok set
    let pieces1 ← seed_engine.pieces.Pieces.fill pieces «at»
    let s1 ← seed_engine.pieces.Pieces.filled pieces1
    let (all, _) ← core.slice.Slice.as_chunks 8#usize s1
    let rows1 ← sources.Rows.add rows keys k (set, signed) all without
    let i1 := Slice.len k
    let i2 ← 4#usize * i1
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U8 8#usize))
        all { start := i2 }
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s4 ← sources.strings pieces1 «at» p s2 s3
    let i3 ← sources.OverP.of over_p signed
    let v1 := deref_mut_back1 s4
    let words1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words1
    let s5 := alloc.vec.Vec.deref v2
    let totals1 ← sources.add_p keys p (set, i3) s5 totals without
    let i4 ← «at» + 1#usize
    let i5 ← sources.SPAN
    let b1 ← core.num.Usize.is_multiple_of i4 i5
    if b1
    then
      let totals2 ← sources.fold totals1
      ok (cont (iter1, rows1, totals2, pieces1, words1))
    else ok (cont (iter1, rows1, totals1, pieces1, words1))

/-- [frazil::sources::gather]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.gather_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (rows : sources.Rows) (totals : Slice Std.U128) (without : Std.U64)
  (k : Slice sources.Want) (p : Slice sources.Want)
  (pieces : seed_engine.pieces.Pieces) (over_p : sources.OverP)
  (words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (sources.Rows × (Slice Std.U128))
  := do
  loop
    (fun (iter1, rows1, totals1, pieces1, words1) => sources.gather_loop.body
      keys without k p over_p iter1 rows1 totals1 pieces1 words1)
    (iter, rows, totals, pieces, words)

/-- [frazil::sources::gather]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.gather
  (keys : seed_engine.keys.Keys) (rid : Array Std.U8 64#usize)
  (p : ((Slice sources.Want) × (Slice sources.Want))) (rows : sources.Rows)
  (totals : Slice Std.U128) (without : Std.U64) :
  Result (sources.Rows × (Slice Std.U128))
  := do
  let (k, p1) := p
  let a ← sources.name rid
  let pieces ← seed_engine.pieces.Pieces.new keys a
  let over_p ← sources.OverP.new keys
  let i := Slice.len p1
  let i1 ← 6#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let words ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← sources.runs k p1
  let s := alloc.vec.Vec.deref v1
  let pieces1 ← seed_engine.pieces.Pieces.fix pieces s
  let s1 ← seed_engine.pieces.Pieces.impl.sets pieces1
  let i2 := Slice.len s1
  sources.gather_loop { start := 0#usize, «end» := i2 } keys rows totals
    without k p1 pieces1 over_p words

/-- [frazil::sources::six]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.six_loop.body
  (totals : Slice Std.U128) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize totals c
    let i1 ← seed_engine.large.reduce_long i
    let a ← Array.update out c i1
    ok (cont (iter1, a))

/-- [frazil::sources::six]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.six_loop
  (iter : core.ops.range.Range Std.Usize) (totals : Slice Std.U128)
  (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, out1) => sources.six_loop.body totals iter1 out1)
    (iter, out)

/-- [frazil::sources::six]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.six (totals : Slice Std.U128) : Result seed_engine.large.Six := do
  let out := Array.repeat 6#usize 0#u64
  let out1 ← sources.six_loop { start := 0#usize, «end» := 6#usize } totals out
  ok out1

/-- [frazil::sources::spread]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.spread_loop.body
  (x : seed_engine.k.K) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array seed_engine.k.K 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 9#usize)) (Array seed_engine.k.K 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← bits >>> c
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let k ← Array.index_usize planes c
      let k1 ← seed_engine.k.K.plus k x
      let a ← Array.update planes c k1
      ok (cont (iter1, a))
    else ok (cont (iter1, planes))

/-- [frazil::sources::spread]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.spread_loop
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array seed_engine.k.K 9#usize) (x : seed_engine.k.K)
  (bits : Std.Usize) :
  Result (Array seed_engine.k.K 9#usize)
  := do
  loop
    (fun (iter1, planes1) => sources.spread_loop.body x bits iter1 planes1)
    (iter, planes)

/-- [frazil::sources::spread]:
    Source: 'frazil/src/sources.rs' -/
@[reducible]
def _root_.frazil.sources.spread
  (planes : Array seed_engine.k.K 9#usize) (x : seed_engine.k.K)
  (bits : Std.Usize) :
  Result (Array seed_engine.k.K 9#usize)
  := do
  sources.spread_loop { start := 0#usize, «end» := 9#usize } planes x bits

/-- [frazil::sources::{frazil::sources::Rows}::planes]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.Rows.planes_loop.body
  (i : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array seed_engine.k.K 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 9#usize)) (Array seed_engine.k.K 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i2 ← i * a
    let i3 ← 4#usize * i1
    let i4 ← i2 + i3
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v { start := i4 }
    let part ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := 4#usize }
    let bits ←
      if a < 16#usize
      then ok (a ||| 256#usize)
      else do
           let i5 ← a - 16#usize
           i5 <<< 4#i32
    let i5 ← Slice.index_usize part 0#usize
    let i6 ← Slice.index_usize part 1#usize
    let i7 ← Slice.index_usize part 2#usize
    let i8 ← Slice.index_usize part 3#usize
    let out1 ← sources.spread out (Array.make 4#usize [ i5, i6, i7, i8 ]) bits
    ok (cont (iter1, out1))

/-- [frazil::sources::{frazil::sources::Rows}::planes]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.Rows.planes_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (i1 : Std.Usize)
  (out : Array seed_engine.k.K 9#usize) :
  Result (Array seed_engine.k.K 9#usize)
  := do
  loop
    (fun (iter1, out1) => sources.Rows.planes_loop.body i z i1 iter1 out1)
    (iter, out)

/-- [frazil::sources::{frazil::sources::Rows}::planes]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.Rows.planes
  (self : sources.Rows) (i : Std.Usize) :
  Result (Array seed_engine.k.K 9#usize)
  := do
  let out := Array.repeat 9#usize seed_engine.k.K.ZERO
  let i1 ← 16#usize * self.halves
  sources.Rows.planes_loop { start := 0#usize, «end» := i1 } self.row 
    self.sums i out

/-- [frazil::sources::follows]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.follows
  (k : Slice sources.Want) (i : Std.Usize) : Result Bool := do
  if i > 0#usize
  then
    let i1 ← i - 1#usize
    let w ← Slice.index_usize k i1
    let w1 ← Slice.index_usize k i
    if w.owner = w1.owner
    then
      let i2 ← i - 1#usize
      let w2 ← Slice.index_usize k i2
      let w3 ← Slice.index_usize k i
      ok (w2.slot = w3.slot)
    else ok false
  else ok false

/-- [frazil::sources::groups]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.groups_loop.body
  (k : Slice sources.Want) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← sources.follows k i
    if b
    then ok (cont (iter1, out))
    else let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))

/-- [frazil::sources::groups]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.groups_loop
  (iter : core.ops.range.Range Std.Usize) (k : Slice sources.Want)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => sources.groups_loop.body k iter1 out1)
    (iter, out)

/-- [frazil::sources::groups]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.groups
  (k : Slice sources.Want) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len k
  let out ←
    sources.groups_loop { start := 0#usize, «end» := i } k (alloc.vec.Vec.new
      Std.Usize)
  let i1 := Slice.len k
  alloc.vec.Vec.push out i1

/-- [frazil::sources::double_e]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.double_e_loop.body
  («by» : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) out
        set
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Array.index_usize «by» i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [frazil::sources::double_e]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.double_e_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  («by» : Array Std.U8 256#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sources.double_e_loop.body «by» iter1 out1)
    (iter, out)

/-- [frazil::sources::double_e]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.double_e
  (out : alloc.vec.Vec Std.U8) («by» : Array Std.U8 256#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len out
  sources.double_e_loop { start := 0#usize, «end» := i } out «by»

/-- [frazil::sources::part_e]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.part_e_loop.body
  (t : seed_engine.keys.Terms) (i : Std.Usize) (slot : Std.Usize)
  (product : Slice (Array Std.U8 256#usize)) (e : seed_engine.small.Small)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i1 ← 1#u32 <<< u
    let i2 ← seed_engine.keys.Terms.slot t slot
    let i3 ← seed_engine.small.Small.phi_at e i1 i i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let a ← Slice.index_usize product i4
    let out1 ← sources.double_e out a
    ok (cont (iter1, out1))

/-- [frazil::sources::part_e]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.part_e_loop
  (iter : core.ops.range.Range Std.Usize) (t : seed_engine.keys.Terms)
  (i : Std.Usize) (slot : Std.Usize) (product : Slice (Array Std.U8 256#usize))
  (e : seed_engine.small.Small) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sources.part_e_loop.body t i slot product e iter1
      out1)
    (iter, out)

/-- [frazil::sources::part_e]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.part_e
  (keys : seed_engine.keys.Keys) (slot : Std.Usize)
  (product : Slice (Array Std.U8 256#usize)) (first : Std.Usize)
  («end» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let e ← seed_engine.keys.Terms.small keys.terms
  let i ← «end» - first
  let i1 ← 1#usize <<< i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let out1 ← alloc.vec.Vec.push out 1#u8
  sources.part_e_loop { start := first, «end» } keys.terms keys.me slot product
    e out1

/-- [frazil::sources::multiples]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.multiples_loop.body
  (i : Std.Usize) (i1 : Std.U8) (a : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i2 ← lift (UScalar.cast .U8 b)
    let i3 ← seed_engine.small.Small.mul { m := i, low := i1 } a i2
    let a1 ← Array.update out b i3
    ok (cont (iter1, a1))

/-- [frazil::sources::multiples]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.multiples_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (a : Std.U8) (out : Array Std.U8 256#usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, out1) => sources.multiples_loop.body i i1 a iter1 out1)
    (iter, out)

/-- [frazil::sources::multiples]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.multiples
  (e : seed_engine.small.Small) (a : Std.U8) :
  Result (Array Std.U8 256#usize)
  := do
  let out := Array.repeat 256#usize 0#u8
  let i ← 1#usize <<< e.m
  sources.multiples_loop { start := 0#usize, «end» := i } e.m e.low a out

/-- [frazil::sources::{frazil::sources::OverE}::new]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.OverE.new_loop.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (product : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some a =>
    let i2 ← lift (UScalar.cast .U8 a)
    let a1 ← sources.multiples { m := i, low := i1 } i2
    let product1 ← alloc.vec.Vec.push product a1
    ok (cont (iter1, product1))

/-- [frazil::sources::{frazil::sources::OverE}::new]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.OverE.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (product : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, product1) => sources.OverE.new_loop.body i i1 iter1 product1)
    (iter, product)

/-- [frazil::sources::{frazil::sources::OverE}::new]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.OverE.new
  (keys : seed_engine.keys.Keys) (slot : Std.Usize) :
  Result sources.OverE
  := do
  let e ← seed_engine.keys.Terms.small keys.terms
  let half ← keys.terms.n / 2#usize
  let i ← 1#usize <<< e.m
  let product := alloc.vec.Vec.with_capacity (Array Std.U8 256#usize) i
  let i1 ← 1#usize <<< e.m
  let product1 ←
    sources.OverE.new_loop { start := 0#usize, «end» := i1 } e.m e.low product
  let s := alloc.vec.Vec.deref product1
  let v ← sources.part_e keys slot s 0#usize half
  let s1 := alloc.vec.Vec.deref product1
  let v1 ← sources.part_e keys slot s1 half keys.terms.n
  ok { half, parts := (Array.make 2#usize [ v, v1 ]), product := product1 }

/-- [frazil::sources::{frazil::sources::Rows}::new]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.Rows.new_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (l : seed_engine.keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : seed_engine.keys.Tag) (o : seed_engine.keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option seed_engine.sealed.Hedge)
  (iter : core.ops.range.Range Std.Usize)
  (small1 : alloc.vec.Vec sources.OverE) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.OverE)) (alloc.vec.Vec sources.OverE))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done small1)
  | some s =>
    let oe ←
      sources.OverE.new
        {
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          me := i3,
          «name» := a1,
          pairs := v,
          sets := v1,
          seeds := v2,
          crews := v3,
          covers := v4,
          tag := t,
          origin := o,
          salt := a2,
          «seal» := o1
        } s
    let small2 ← alloc.vec.Vec.push small1 oe
    ok (cont (iter1, small2))

/-- [frazil::sources::{frazil::sources::Rows}::new]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.Rows.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : seed_engine.keys.Tag)
  (o : seed_engine.keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option seed_engine.sealed.Hedge) (small1 : alloc.vec.Vec sources.OverE)
  :
  Result (alloc.vec.Vec sources.OverE)
  := do
  loop
    (fun (iter1, small2) => sources.Rows.new_loop.body i i1 a l i2 i3 a1 v v1
      v2 v3 v4 t o a2 o1 iter1 small2)
    (iter, small1)

/-- [frazil::sources::{frazil::sources::Rows}::new]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.Rows.new
  (keys : seed_engine.keys.Keys) (k : Slice sources.Want) :
  Result sources.Rows
  := do
  let i := Slice.len k
  let row ← 4#usize * i
  let s ← seed_engine.keys.Terms.small keys.terms
  let halves ← core.num.Usize.div_ceil s.m 4#usize
  let small1 ←
    sources.Rows.new_loop { start := 0#usize, «end» := keys.terms.slots }
      keys.terms.n keys.terms.f keys.terms.holders keys.terms.long
      keys.terms.slots keys.me keys.name keys.pairs keys.sets keys.seeds
      keys.crews keys.covers keys.tag keys.origin keys.salt keys.seal
      (alloc.vec.Vec.new sources.OverE)
  let i1 := alloc.vec.Vec.len small1
  let weights ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← 16#usize * halves
  let i3 ← i2 * row
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← sources.groups k
  ok { groups := v1, small := small1, weights, halves, row, sums }

/-- [frazil::sources::{impl core::ops::drop::Drop for frazil::sources::Expanded}::drop]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.Expanded.Insts.CoreOpsDropDrop.drop
  (self : sources.Expanded) : Result sources.Expanded := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.k
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.own_k
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes) self.p
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes) self.own_p
  ok { k := v, own_k := v1, p := v2, own_p := v3 }

/-- [frazil::sources::expand_under]: loop body 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.expand_under_loop0.body
  (rows : sources.Rows) (e : seed_engine.small.Small)
  (z : Array seed_engine.k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec seed_engine.k.K)
  (sums : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.k.K)) ((alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (points, sums))
  | some i =>
    let planes ← sources.Rows.planes rows i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.k.K)) z
        { «end» := e.m }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.k.K)) planes
        { «end» := e.m }
    let k ← seed_engine.k.K.dot s s1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) points i
    let k1 ← Array.index_usize planes 8#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) sums i
    let sums1 := index_mut_back1 k1
    let points1 := index_mut_back k
    ok (cont (iter1, points1, sums1))

/-- [frazil::sources::expand_under]: loop 0:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.expand_under_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : sources.Rows)
  (e : seed_engine.small.Small) (z : Array seed_engine.k.K 8#usize)
  (points : alloc.vec.Vec seed_engine.k.K)
  (sums : alloc.vec.Vec seed_engine.k.K) :
  Result ((alloc.vec.Vec seed_engine.k.K) × (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, points1, sums1) => sources.expand_under_loop0.body rows e z
      iter1 points1 sums1)
    (iter, points, sums)

/-- [frazil::sources::expand_under]: loop body 1:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop_body]
def _root_.frazil.sources.expand_under_loop1.body
  (totals : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.large.Six)
  (v1 : alloc.vec.Vec seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.large.Six) × (alloc.vec.Vec seed_engine.large.Six))
    ((alloc.vec.Vec seed_engine.large.Six) × (alloc.vec.Vec
    seed_engine.large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) totals
    let i1 ← 12#usize * i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v2 { start := i1 }
    let s1 ← sources.six s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) v i
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) totals
    let i2 ← 12#usize * i
    let i3 ← i2 + 6#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U128) v3 { start := i3 }
    let s3 ← sources.six s2
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) v1 i
    let v4 := index_mut_back1 s3
    let v5 := index_mut_back s1
    ok (cont (iter1, v5, v4))

/-- [frazil::sources::expand_under]: loop 1:
    Source: 'frazil/src/sources.rs' -/
@[rust_loop]
def _root_.frazil.sources.expand_under_loop1
  (iter : core.ops.range.Range Std.Usize)
  (totals : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (v : alloc.vec.Vec seed_engine.large.Six)
  (v1 : alloc.vec.Vec seed_engine.large.Six) :
  Result ((alloc.vec.Vec seed_engine.large.Six) × (alloc.vec.Vec
    seed_engine.large.Six))
  := do
  loop
    (fun (iter1, v2, v3) => sources.expand_under_loop1.body totals iter1 v2 v3)
    (iter, v, v1)

/-- [frazil::sources::expand_under]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.expand_under
  (keys : seed_engine.keys.Keys) (rid : Array Std.U8 64#usize)
  (k : Slice sources.Want) (p : Slice sources.Want) (without : Std.U64) :
  Result sources.Expanded
  := do
  let rows ← sources.Rows.new keys k
  let i := Slice.len p
  let i1 ← 12#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i1
  let totals ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U128.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) totals
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (rows1, s1) ← sources.gather keys rid (k, p) rows s without
  let e ← seed_engine.keys.Terms.small keys.terms
  let zero ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
  let z ← seed_engine.k.K.powers e
  let i2 := Slice.len k
  let points ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i2
  let i3 := Slice.len k
  let sums ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i3
  let i4 := Slice.len p
  let v2 ←
    alloc.vec.from_elem seed_engine.large.Six.Insts.CoreCloneClone zero i4
  let i5 := Slice.len p
  let v3 ←
    alloc.vec.from_elem seed_engine.large.Six.Insts.CoreCloneClone zero i5
  let i6 := Slice.len k
  let v4 := deref_mut_back1 s1
  let totals1 := deref_mut_back v4
  let (v5, v6) ←
    sources.expand_under_loop0 { start := 0#usize, «end» := i6 } rows1 e z
      points sums
  let i7 := Slice.len p
  let (v7, v8) ←
    sources.expand_under_loop1 { start := 0#usize, «end» := i7 } totals1 v2 v3
  ok { k := v5, own_k := v6, p := v7, own_p := v8 }

/-- [frazil::sources::expand]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.expand
  (keys : seed_engine.keys.Keys) (rid : Array Std.U8 64#usize)
  (k : Slice sources.Want) (p : Slice sources.Want) :
  Result sources.Expanded
  := do
  sources.expand_under keys rid k p 0#u64

/-- [frazil::sources::keeper_blind]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.keeper_blind
  (index : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← sources.kit index
  let i2 ← i1 + 224#usize
  let i3 ← 3#usize * i
  i2 + i3

/-- [frazil::sources::keeper_key]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.keeper_key
  (index : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← sources.kit index
  let i2 ← i1 + 128#usize
  let i3 ← 3#usize * i
  i2 + i3

/-- [frazil::sources::coin]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.coin (index : Std.Usize) : Result Std.Usize := do
  let i ← 2#usize <<< 20#i32
  let i1 ← i + index
  sources.ROOM * i1

/-- [frazil::sources::coin_key]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.coin_key
  (index : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← sources.coin index
  let i2 ← i1 + 4#usize
  let i3 ← 6#usize * i
  i2 + i3

/-- [frazil::sources::_]
    Source: 'frazil/src/sources.rs' -/
@[global_simps, irreducible]
def _root_.frazil.sources._ : Result Unit := do
  let i ← sources.MOST
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← lift (UScalar.cast .U128 core.num.U64.MAX)
  let i3 ← seed_engine.large.P
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← i2 * i4
  let i6 ← core.num.U128.MAX / i5
  massert (i1 < i6)

/-- [frazil::sources::verdicts]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.verdicts (index : Std.Usize) : Result Std.Usize := do
  let i ← sources.kit index
  i + 320#usize

/-- [frazil::sources::{impl core::clone::Clone for frazil::sources::Want}::clone]:
    Source: 'frazil/src/sources.rs' -/
def _root_.frazil.sources.Want.Insts.CoreCloneClone.clone
  (self : sources.Want) : Result sources.Want := do
  ok self

/-- Trait implementation: [frazil::sources::{impl core::clone::Clone for frazil::sources::Want}]
    Source: 'frazil/src/sources.rs' -/
@[reducible]
def _root_.frazil.sources.Want.Insts.CoreCloneClone : core.clone.Clone sources.Want := {
  clone := sources.Want.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::sources::{impl core::marker::Copy for frazil::sources::Want}]
    Source: 'frazil/src/sources.rs' -/
@[reducible]
def _root_.frazil.sources.Want.Insts.CoreMarkerCopy : core.marker.Copy sources.Want := {
  cloneInst := sources.Want.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::sources::{impl core::ops::drop::Drop for frazil::sources::Expanded}]
    Source: 'frazil/src/sources.rs' -/
@[reducible]
def _root_.frazil.sources.Expanded.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  sources.Expanded := {
  drop := sources.Expanded.Insts.CoreOpsDropDrop.drop
}

end frazil
