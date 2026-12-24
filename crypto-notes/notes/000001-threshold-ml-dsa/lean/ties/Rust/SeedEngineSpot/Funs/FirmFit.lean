-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSpot.Types
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::fit::differs_values]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.differs_values_loop.body
  (x : Slice Std.U32) (y : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    if i1 != i2
    then ok (done o)
    else ok (cont iter1)

/-- [seed_engine::firm::fit::differs_values]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.differs_values_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.fit.differs_values_loop.body x y iter1)
    iter

/-- [seed_engine::firm::fit::differs_values]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.differs_values
  (x : Slice Std.U32) (y : Slice Std.U32) : Result (Option Std.Usize) := do
  let i := Slice.len x
  firm.fit.differs_values_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::firm::fit::differs_k]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.differs_k_loop.body
  (a : Slice k.K) (b : Slice k.K) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let k1 ← Slice.index_usize a i
    let k2 ← Slice.index_usize b i
    let b1 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 k1 k2
    if b1
    then ok (done o)
    else ok (cont iter1)

/-- [seed_engine::firm::fit::differs_k]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.differs_k_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice k.K) (b : Slice k.K) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.fit.differs_k_loop.body a b iter1)
    iter

/-- [seed_engine::firm::fit::differs_k]:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.differs_k
  (a : Slice k.K) (b : Slice k.K) (count : Std.Usize) :
  Result (Option Std.Usize)
  := do
  firm.fit.differs_k_loop { start := 0#usize, «end» := count } a b

/-- [seed_engine::firm::fit::differs_bits]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.differs_bits_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let gap ← lift (i1 ^^^ i2)
    if gap != 0#u64
    then
      let i3 ← i % w
      let i4 ← 64#usize * i3
      let i5 ← core.num.U64.trailing_zeros gap
      let i6 ← lift (UScalar.cast .Usize i5)
      let i7 ← i4 + i6
      ok (done (some i7))
    else ok (cont iter1)

/-- [seed_engine::firm::fit::differs_bits]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.differs_bits_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (w : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.fit.differs_bits_loop.body a b w iter1)
    iter

/-- [seed_engine::firm::fit::differs_bits]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.differs_bits
  (a : Slice Std.U64) (b : Slice Std.U64) (w : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len a
  firm.fit.differs_bits_loop { start := 0#usize, «end» := i } a b w

/-- [seed_engine::firm::fit::differs_wide]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.differs_wide_loop.body
  (u : Slice Std.U64) (v : Slice Std.U64) (bits : Std.U64)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 ← Slice.index_usize u i
    let i2 ← Slice.index_usize v i
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← lift (i3 &&& bits)
    if i4 != 0#u64
    then ok (done o)
    else ok (cont iter1)

/-- [seed_engine::firm::fit::differs_wide]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.differs_wide_loop
  (iter : core.ops.range.Range Std.Usize) (u : Slice Std.U64)
  (v : Slice Std.U64) (bits : Std.U64) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.fit.differs_wide_loop.body u v bits iter1)
    iter

/-- [seed_engine::firm::fit::differs_wide]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.differs_wide
  (u : Slice Std.U64) (v : Slice Std.U64) (bits : Std.U64) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len u
  firm.fit.differs_wide_loop { start := 0#usize, «end» := i } u v bits

/-- [seed_engine::firm::fit::mask]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.mask
  (ring : program.Ring) (other : Std.U64) : Result Std.U64 := do
  match ring with
  | program.Ring.Bit => ok other
  | program.Ring.Residue => ok other
  | program.Ring.K => ok other
  | program.Ring.F => ok other
  | program.Ring.Z n => gr.mask n
  | program.Ring.L n => gr.mask n
  | program.Ring.P => ok other
  | program.Ring.Six => ok other
  | program.Ring.Short => ok other
  | program.Ring.P26 => ok other
  | program.Ring.Large => ok other
  | program.Ring.Large6 => ok other

/-- [seed_engine::firm::fit::flat_large]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.flat_large_loop.body
  (x : Slice large.Six) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← Slice.index_usize x i
    let s1 ← lift (Array.to_slice s)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::flat_large]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.flat_large_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (x : Slice large.Six) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.fit.flat_large_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::flat_large]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.flat_large
  (out : alloc.vec.Vec Std.U64) (x : Slice large.Six) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  firm.fit.flat_large_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::fit::flat_l]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.flat_l_loop.body
  (x : Slice lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize x i
    let s ← lift (Array.to_slice l)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::flat_l]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.flat_l_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (x : Slice lam.Lam) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => firm.fit.flat_l_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::flat_l]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.flat_l
  (out : alloc.vec.Vec Std.U64) (x : Slice lam.Lam) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  firm.fit.flat_l_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::fit::words]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.words (x : store.Data) : Result (alloc.vec.Vec Std.U64) := do
  let s ← store.Data.wide x
  let i := Slice.len s
  let s1 ← store.Data.l x
  let i1 := Slice.len s1
  let i2 ← 256#usize * i1
  let i3 ← i + i2
  let s2 ← store.Data.large x
  let i4 := Slice.len s2
  let i5 ← 6#usize * i4
  let i6 ← i3 + i5
  let out := alloc.vec.Vec.with_capacity Std.U64 i6
  let s3 ← store.Data.wide x
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s3
  let s4 ← store.Data.l x
  let out2 ← firm.fit.flat_l out1 s4
  let s5 ← store.Data.large x
  firm.fit.flat_large out2 s5

/-- [seed_engine::firm::fit::flat_p]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.flat_p_loop.body
  (x : Slice fp.P) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize x i
    let s ← lift (Array.to_slice p)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::flat_p]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.flat_p_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (x : Slice fp.P) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.fit.flat_p_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::flat_p]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.flat_p
  (out : alloc.vec.Vec Std.U32) (x : Slice fp.P) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len x
  firm.fit.flat_p_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::fit::flat_f]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.flat_f_loop.body
  (x : Slice fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let s ← lift (Array.to_slice f)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::flat_f]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.flat_f_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (x : Slice fq.F) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.fit.flat_f_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::flat_f]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.flat_f
  (out : alloc.vec.Vec Std.U32) (x : Slice fq.F) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len x
  firm.fit.flat_f_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::fit::flat]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.flat (x : store.Data) : Result (alloc.vec.Vec Std.U32) := do
  let s ← store.Data.residues x
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let s1 ← store.Data.f x
  let out1 ← firm.fit.flat_f out s1
  let s2 ← store.Data.p x
  firm.fit.flat_p out1 s2

/-- [seed_engine::firm::fit::differs]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.differs
  (ring : program.Ring) (count : Std.Usize) (a : store.Data) (b : store.Data) :
  Result (Option Std.Usize)
  := do
  let v ← firm.fit.words a
  let s := alloc.vec.Vec.deref v
  let v1 ← firm.fit.words b
  let s1 := alloc.vec.Vec.deref v1
  let i ← firm.fit.mask ring core.num.U64.MAX
  let o ← firm.fit.differs_wide s s1 i
  match o with
  | none =>
    let s2 ← store.Data.words a
    let s3 ← store.Data.words b
    let i1 ← core.num.Usize.div_ceil count 64#usize
    let o1 ← firm.fit.differs_bits s2 s3 i1
    match o1 with
    | none =>
      let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.K
      if b1
      then
        let s4 ← store.Data.k a
        let s5 ← store.Data.k b
        firm.fit.differs_k s4 s5 count
      else
        let v2 ← firm.fit.flat a
        let s4 := alloc.vec.Vec.deref v2
        let v3 ← firm.fit.flat b
        let s5 := alloc.vec.Vec.deref v3
        firm.fit.differs_values s4 s5
    | some _ => ok o1
  | some _ => ok o

/-- [seed_engine::firm::fit::add_values]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.add_values_loop.body
  (x : Slice Std.U32) (short : Bool) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) (w : (Std.U8 × Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Std.U8 × Std.U32 × Std.U32)) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let a ← Slice.index_usize sum l
    let b ← Slice.index_usize x l
    let (i, i1, i2, i3) ←
      if short
      then
        do
        let (i4, i5, i6) := w
        let i7 ← fp.mul i6 b
        let i8 ← fp.add a i7
        ok (i4, i5, i6, i8)
      else
        do
        let (i4, i5, i6) := w
        let i7 ← mldsa.ring.mul i5 b
        let i8 ← mldsa.ring.add a i7
        ok (i4, i5, i6, i8)
    let s ← Slice.update sum l i3
    ok (cont (iter1, s, (i, i1, i2)))

/-- [seed_engine::firm::fit::add_values]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.add_values_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (x : Slice Std.U32) (w : (Std.U8 × Std.U32 × Std.U32)) (short : Bool) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1, w1) => firm.fit.add_values_loop.body x short iter1 sum1
      w1)
    (iter, sum, w)

/-- [seed_engine::firm::fit::add_values]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.add_values
  (sum : Slice Std.U32) (x : Slice Std.U32) (w : (Std.U8 × Std.U32 × Std.U32))
  (short : Bool) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len sum
  firm.fit.add_values_loop { start := 0#usize, «end» := i } sum x w short

/-- [seed_engine::firm::fit::point]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.point
  (terms1 : keys.Terms) («at» : firm.fit.At) :
  Result (Std.U8 × Std.U32 × Std.U32)
  := do
  match «at» with
  | firm.fit.At.Holder v =>
    let i ← lift (UScalar.cast .U8 v)
    let i1 ← i + 1#u8
    let i2 ← lift (UScalar.cast .U32 v)
    let i3 ← i2 + 1#u32
    let i4 ← lift (UScalar.cast .U32 v)
    let i5 ← i4 + 1#u32
    ok (i1, i3, i5)
  | firm.fit.At.Slot s =>
    let i ← keys.Terms.slot terms1 s
    let i1 ← lift (UScalar.cast .U32 s)
    let i2 ← mldsa.ring.sub 0#u32 i1
    let i3 ← lift (UScalar.cast .U32 s)
    let i4 ← fp.sub 0#u32 i3
    ok (i, i2, i4)

/-- [seed_engine::firm::fit::weight]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.weight_loop.body
  (j : Std.Usize) (e : small.Small) (all : alloc.vec.Vec Std.Usize)
  (x : (Std.U8 × Std.U32 × Std.U32)) (iter : core.ops.range.Range Std.Usize)
  (a : Std.U8) (b : Std.U32) (c : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.U32 ×
    Std.U32) (Std.U8 × Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b, c))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i2 ← lift (UScalar.cast .U32 i1)
    let u ← i2 + 1#u32
    let i3 ← lift (UScalar.cast .U32 j)
    let own ← i3 + 1#u32
    let (i4, i5, i6) := x
    let i7 ← lift (UScalar.cast .U8 u)
    let i8 ← lift (i4 ^^^ i7)
    let i9 ← lift (own ^^^ u)
    let i10 ← lift (UScalar.cast .U8 i9)
    let i11 ← small.Small.inverse e i10
    let i12 ← small.Small.mul e i8 i11
    let a1 ← small.Small.mul e a i12
    let i13 ← mldsa.ring.sub i5 u
    let i14 ← mldsa.ring.sub own u
    let i15 ← fq.inverse i14
    let i16 ← mldsa.ring.mul i13 i15
    let b1 ← mldsa.ring.mul b i16
    let i17 ← fp.sub i6 u
    let i18 ← fp.sub own u
    let i19 ← fp.inverse i18
    let i20 ← fp.mul i17 i19
    let c1 ← fp.mul c i20
    ok (cont (iter1, a1, b1, c1))

/-- [seed_engine::firm::fit::weight]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.weight_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (e : small.Small)
  (all : alloc.vec.Vec Std.Usize) (x : (Std.U8 × Std.U32 × Std.U32))
  (a : Std.U8) (b : Std.U32) (c : Std.U32) :
  Result (Std.U8 × Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, a1, b1, c1) => firm.fit.weight_loop.body j e all x iter1 a1 b1
      c1)
    (iter, a, b, c)

/-- [seed_engine::firm::fit::weight]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.weight
  (terms1 : keys.Terms) (panel : Std.U32) (j : Std.Usize) («at» : firm.fit.At)
  :
  Result (Std.U8 × Std.U32 × Std.U32)
  := do
  let e ← keys.Terms.small terms1
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let all ← program.members i2
  let x ← firm.fit.point terms1 «at»
  let i3 := alloc.vec.Vec.len all
  firm.fit.weight_loop { start := 0#usize, «end» := i3 } j e all x 1#u8 1#u32
    1#u32

/-- [seed_engine::firm::fit::through_values]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.through_values_loop.body
  (terms1 : keys.Terms) (short : Bool) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) («at» : firm.fit.At)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← panel >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ← Slice.index_usize all i
      let w ← firm.fit.weight terms1 panel i4 «at»
      let d ← Slice.index_usize points i
      let v ← firm.fit.flat d
      let x ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) x
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← firm.fit.add_values s s1 w short
      let sum1 := deref_mut_back s2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::firm::fit::through_values]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.through_values_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms) (short : Bool)
  (all : Slice Std.Usize) (points : Slice store.Data) (panel : Std.U32)
  («at» : firm.fit.At) (sum : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.through_values_loop.body terms1 short all
      points panel «at» iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::through_values]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through_values
  (terms1 : keys.Terms) (p : (Std.Usize × Bool)) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) («at» : firm.fit.At) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (len, short) := p
  let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 len
  let i := Slice.len all
  firm.fit.through_values_loop { start := 0#usize, «end» := i } terms1 short
    all points panel «at» sum

/-- [seed_engine::firm::fit::add_k]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.add_k_loop.body
  (x : Slice k.K) (w : k.K) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let k1 ← Slice.index_usize sum l
    let k2 ← Slice.index_usize x l
    let k3 ← k.K.times k2 w
    let k4 ← k.K.plus k1 k3
    let s ← Slice.update sum l k4
    ok (cont (iter1, s))

/-- [seed_engine::firm::fit::add_k]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.add_k_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice k.K) (x : Slice k.K)
  (w : k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.add_k_loop.body x w iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::add_k]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.add_k
  (sum : Slice k.K) (x : Slice k.K) (w : k.K) : Result (Slice k.K) := do
  let i := Slice.len sum
  firm.fit.add_k_loop { start := 0#usize, «end» := i } sum x w

/-- [seed_engine::firm::fit::through_k]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.through_k_loop.body
  (terms1 : keys.Terms) (all : Slice Std.Usize) (points : Slice store.Data)
  (panel : Std.U32) («at» : firm.fit.At) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← panel >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let d ← Slice.index_usize points i
      let s1 ← store.Data.k d
      let i4 ← Slice.index_usize all i
      let (i5, _, _) ← firm.fit.weight terms1 panel i4 «at»
      let k1 ← k.K.embed e i5
      let s2 ← firm.fit.add_k s s1 k1
      let sum1 := deref_mut_back s2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::firm::fit::through_k]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.through_k_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (all : Slice Std.Usize) (points : Slice store.Data) (panel : Std.U32)
  («at» : firm.fit.At) (e : small.Small) (sum : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.through_k_loop.body terms1 all points panel
      «at» e iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::through_k]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through_k
  (terms1 : keys.Terms) (count : Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) («at» : firm.fit.At) :
  Result (alloc.vec.Vec k.K)
  := do
  let e ← keys.Terms.small terms1
  let sum ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO count
  let i := Slice.len all
  firm.fit.through_k_loop { start := 0#usize, «end» := i } terms1 all points
    panel «at» e sum

/-- [seed_engine::firm::fit::through_bits]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.through_bits_loop.body
  (terms1 : keys.Terms) (count : Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) («at» : firm.fit.At)
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i2 =>
    let i3 ← Slice.index_usize all i2
    let i4 ← panel >>> i3
    let i5 ← lift (i4 &&& 1#u32)
    if i5 = 1#u32
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let d ← Slice.index_usize points i2
      let s1 ← store.Data.words d
      let i6 ← core.num.Usize.div_ceil count 64#usize
      let i7 ← Slice.index_usize all i2
      let (i8, _, _) ← firm.fit.weight terms1 panel i7 «at»
      let s2 ← small.Small.add_scaled { m := i, low := i1 } s s1 i6 i8
      let sum1 := deref_mut_back s2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::firm::fit::through_bits]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.through_bits_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (count : Std.Usize) (all : Slice Std.Usize) (points : Slice store.Data)
  (panel : Std.U32) («at» : firm.fit.At) (i : Std.Usize) (i1 : Std.U8)
  (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.through_bits_loop.body terms1 count all
      points panel «at» i i1 iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::through_bits]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through_bits
  (terms1 : keys.Terms) (count : Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) («at» : firm.fit.At) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let e ← keys.Terms.small terms1
  let i ← core.num.Usize.div_ceil count 64#usize
  let i1 ← e.m * i
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := Slice.len all
  firm.fit.through_bits_loop { start := 0#usize, «end» := i2 } terms1 count all
    points panel «at» e.m e.low sum

/-- [seed_engine::firm::fit::add_large]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.add_large_loop.body
  (y : Slice Std.U64) (w : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i ← Slice.index_usize sum l
    let i1 ← Slice.index_usize y l
    let i2 ← large.mul w i1
    let i3 ← large.add i i2
    let s ← Slice.update sum l i3
    ok (cont (iter1, s))

/-- [seed_engine::firm::fit::add_large]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.add_large_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (y : Slice Std.U64) (w : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.add_large_loop.body y w iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::add_large]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.add_large
  (sum : Slice Std.U64) (y : Slice Std.U64) (w : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len sum
  firm.fit.add_large_loop { start := 0#usize, «end» := i } sum y w

/-- [seed_engine::firm::fit::weight_large]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.weight_large_loop.body
  (j : Std.Usize) (x : Std.U64) (rest : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64) (under : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», under))
  | some k1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        rest k1
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 + 1#u64
    let i3 ← large.sub x i2
    let over1 ← large.mul «over» i3
    let i4 ← lift (UScalar.cast .U64 j)
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        rest k1
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← large.sub i4 i6
    let under1 ← large.mul under i7
    ok (cont (iter1, over1, under1))

/-- [seed_engine::firm::fit::weight_large]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.weight_large_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (x : Std.U64)
  (rest : alloc.vec.Vec Std.Usize) («over» : Std.U64) (under : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, over1, under1) => firm.fit.weight_large_loop.body j x rest
      iter1 over1 under1)
    (iter, «over», under)

/-- [seed_engine::firm::fit::weight_large]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.weight_large
  (panel : Std.U32) (j : Std.Usize) (x : Std.U64) : Result Std.U64 := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let rest ← program.members i2
  let i3 := alloc.vec.Vec.len rest
  let («over», under) ←
    firm.fit.weight_large_loop { start := 0#usize, «end» := i3 } j x rest 1#u64
      1#u64
  let i4 ← large.inverse under
  large.mul «over» i4

/-- [seed_engine::firm::fit::through_large]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.through_large_loop.body
  (all : Slice Std.Usize) (points : Slice store.Data) (panel : Std.U32)
  (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← panel >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ← Slice.index_usize all i
      let w ← firm.fit.weight_large panel i4 x
      let d ← Slice.index_usize points i
      let v ← firm.fit.words d
      let y ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) y
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← firm.fit.add_large s s1 w
      let sum1 := deref_mut_back s2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::firm::fit::through_large]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.through_large_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) (x : Std.U64)
  (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.through_large_loop.body all points panel x
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::through_large]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through_large
  (all : Slice Std.Usize) (points : Slice store.Data) (panel : Std.U32)
  (x : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let d ← Slice.index_usize points 0#usize
  let v ← firm.fit.words d
  let i := alloc.vec.Vec.len v
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len all
  firm.fit.through_large_loop { start := 0#usize, «end» := i1 } all points
    panel x sum

/-- [seed_engine::firm::fit::add_whole]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.add_whole_loop.body
  (x : Slice lam.Lam) (w : lam.Lam) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let l1 ← Slice.index_usize sum l
    let l2 ← Slice.index_usize x l
    let l3 ← lam.Lam.times l2 w n
    let l4 ← lam.Lam.plus l1 l3 n
    let s ← Slice.update sum l l4
    ok (cont (iter1, s))

/-- [seed_engine::firm::fit::add_whole]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.add_whole_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice lam.Lam)
  (x : Slice lam.Lam) (w : lam.Lam) (n : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.add_whole_loop.body x w n iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::add_whole]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.add_whole
  (sum : Slice lam.Lam) (x : Slice lam.Lam) (w : lam.Lam) (n : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  let i := Slice.len sum
  firm.fit.add_whole_loop { start := 0#usize, «end» := i } sum x w n

/-- [seed_engine::firm::fit::through_l]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.through_l_loop.body
  (e : small.Small) (n : Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) (label : Std.U8)
  (z : alloc.vec.Vec lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← panel >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let s := alloc.vec.Vec.deref z
      let i4 ← Slice.index_usize all i
      let a ← gr.lagrange e panel i4 label
      let w ← lam.Lam.embed s a n
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let d ← Slice.index_usize points i
      let s2 ← store.Data.l d
      let s3 ← firm.fit.add_whole s1 s2 w n
      let sum1 := deref_mut_back s3
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::firm::fit::through_l]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.through_l_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small) (n : Std.Usize)
  (all : Slice Std.Usize) (points : Slice store.Data) (panel : Std.U32)
  (label : Std.U8) (sum : alloc.vec.Vec lam.Lam) (z : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.through_l_loop.body e n all points panel
      label z iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::through_l]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through_l
  (e : small.Small) (n : Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) (label : Std.U8) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  let d ← Slice.index_usize points 0#usize
  let s ← store.Data.l d
  let i := Slice.len s
  let sum ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO i
  let z ← lam.Lam.powers e n
  let i1 := Slice.len all
  firm.fit.through_l_loop { start := 0#usize, «end» := i1 } e n all points
    panel label sum z

/-- [seed_engine::firm::fit::through_z]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.through_z_loop.body
  (e : small.Small) (n : Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) (label : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← panel >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let d ← Slice.index_usize points i
      let s1 ← store.Data.wide d
      let i4 ← Slice.index_usize all i
      let a ← gr.lagrange e panel i4 label
      let s2 ← gr.add_scaled e s s1 a n
      let sum1 := deref_mut_back s2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::firm::fit::through_z]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.through_z_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small) (n : Std.Usize)
  (all : Slice Std.Usize) (points : Slice store.Data) (panel : Std.U32)
  (label : Std.U8) (sum : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sum1) => firm.fit.through_z_loop.body e n all points panel
      label iter1 sum1)
    (iter, sum)

/-- [seed_engine::firm::fit::through_z]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through_z
  (e : small.Small) (n : Std.Usize) (all : Slice Std.Usize)
  (points : Slice store.Data) (panel : Std.U32) (label : Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let d ← Slice.index_usize points 0#usize
  let v ← firm.fit.words d
  let i := alloc.vec.Vec.len v
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len all
  let sum1 ←
    firm.fit.through_z_loop { start := 0#usize, «end» := i1 } e n all points
      panel label sum
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum1)
  let s1 ← lifts.cut s n
  ok (deref_mut_back s1)

/-- [seed_engine::firm::fit::point_wide]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.point_wide
  (terms1 : keys.Terms) («at» : firm.fit.At) : Result (Std.U8 × Std.U64) := do
  match «at» with
  | firm.fit.At.Holder v =>
    let i ← lift (UScalar.cast .U8 v)
    let i1 ← i + 1#u8
    let i2 ← lift (UScalar.cast .U64 v)
    let i3 ← i2 + 1#u64
    ok (i1, i3)
  | firm.fit.At.Slot s =>
    let i ← keys.Terms.slot terms1 s
    let i1 ← lift (UScalar.cast .U64 s)
    let i2 ← large.sub 0#u64 i1
    ok (i, i2)

/-- [seed_engine::firm::fit::through_wide]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through_wide
  (terms1 : keys.Terms) (ring : program.Ring) (holders : Std.U32)
  (points : Slice store.Data) (panel : Std.U32) («at» : firm.fit.At) :
  Result store.Data
  := do
  let e ← keys.Terms.small terms1
  let all ← program.members holders
  let (label, x) ← firm.fit.point_wide terms1 «at»
  match ring with
  | program.Ring.Bit =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.Residue =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.K =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.F =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.Z n =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_z e n s points panel label
    ok (store.Data.Wide v)
  | program.Ring.L n =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_l e n s points panel label
    ok (store.Data.L v)
  | program.Ring.P =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.Six =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.Short =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.P26 =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.Large =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    ok (store.Data.Wide v)
  | program.Ring.Large6 =>
    let s := alloc.vec.Vec.deref all
    let v ← firm.fit.through_large s points panel x
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← large.elements s1
    ok (store.Data.Large v2)

/-- [seed_engine::firm::fit::through]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.through
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) (panel : Std.U32)
  («at» : firm.fit.At) :
  Result store.Data
  := do
  let b : Bool ←
    match ring with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok false
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z _ => ok true
    | program.Ring.L _ => ok true
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok true
    | program.Ring.Large6 => ok true
  if b
  then firm.fit.through_wide terms1 ring holders points panel «at»
  else
    let all ← program.members holders
    let short : Bool ←
      match ring with
      | program.Ring.Bit => ok false
      | program.Ring.Residue => ok false
      | program.Ring.K => ok false
      | program.Ring.F => ok false
      | program.Ring.Z _ => ok false
      | program.Ring.L _ => ok false
      | program.Ring.P => ok false
      | program.Ring.Six => ok false
      | program.Ring.Short => ok true
      | program.Ring.P26 => ok true
      | program.Ring.Large => ok false
      | program.Ring.Large6 => ok false
    match ring with
    | program.Ring.Bit =>
      let s := alloc.vec.Vec.deref all
      let v ← firm.fit.through_bits terms1 count s points panel «at»
      ok (store.Data.Words v)
    | program.Ring.Residue =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.Residue count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.Residue v
    | program.Ring.K =>
      let s := alloc.vec.Vec.deref all
      let v ← firm.fit.through_k terms1 count s points panel «at»
      ok (store.Data.K v)
    | program.Ring.F =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.F count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.F v
    | program.Ring.Z _ =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s ring count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed ring v
    | program.Ring.L _ =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s ring count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed ring v
    | program.Ring.P =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.P count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.P v
    | program.Ring.Six =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.Six count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.Six v
    | program.Ring.Short =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.Short count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.Short v
    | program.Ring.P26 =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.P26 count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.P26 v
    | program.Ring.Large =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.Large count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.Large v
    | program.Ring.Large6 =>
      let s ← keys.Terms.small terms1
      let len ← firm.sweep.row s program.Ring.Large6 count false
      let s1 := alloc.vec.Vec.deref all
      let v ← firm.fit.through_values terms1 (len, short) s1 points panel «at»
      firm.sweep.typed program.Ring.Large6 v

/-- [seed_engine::firm::fit::on]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.on_loop.body
  (terms1 : keys.Terms) (lane : program.Ring) (holders : Std.U32)
  (single : Slice store.Data) (panel : Std.U32)
  (these : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (good : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        these i
    let there ←
      firm.fit.through terms1 lane 1#usize holders single panel
        (firm.fit.At.Holder i1)
    let d ← Slice.index_usize single i
    let o1 ← firm.fit.differs lane 1#usize there d
    let b := core.option.Option.is_some o1
    if b
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          these i
      let i3 ← 1#u32 <<< i2
      let i4 ← lift (~~~ i3)
      let good1 ← lift (good &&& i4)
      ok (cont (iter1, good1))
    else ok (cont (iter1, good))

/-- [seed_engine::firm::fit::on]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.on_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (lane : program.Ring) (holders : Std.U32) (single : Slice store.Data)
  (panel : Std.U32) (these : alloc.vec.Vec Std.Usize) (good : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, good1) => firm.fit.on_loop.body terms1 lane holders single
      panel these iter1 good1)
    (iter, good)

/-- [seed_engine::firm::fit::on]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.on
  (terms1 : keys.Terms) (lane : program.Ring) (holders : Std.U32)
  (single : Slice store.Data) (panel : Std.U32) :
  Result Std.U32
  := do
  let these ← program.members holders
  let i := alloc.vec.Vec.len these
  firm.fit.on_loop { start := 0#usize, «end» := i } terms1 lane holders single
    panel these holders

/-- [seed_engine::firm::fit::{seed_engine::firm::fit::Field}::single]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.single
  (self : firm.fit.Field) (y : k.K) : Result store.Data := do
  match self with
  | firm.fit.Field.Big _ =>
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ y ] : Array k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y1
    ok (store.Data.K ret)
  | firm.fit.Field.Long =>
    let i ← Array.index_usize y 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U32
        1#usize))
    let ret := alloc.slice.Slice.into_vec y1
    ok (store.Data.Residues ret)
  | firm.fit.Field.Short =>
    let i ← Array.index_usize y 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U32
        1#usize))
    let ret := alloc.slice.Slice.into_vec y1
    ok (store.Data.Residues ret)
  | firm.fit.Field.Large =>
    let i ← Array.index_usize y 0#usize
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U64
        1#usize))
    let ret := alloc.slice.Slice.into_vec y1
    ok (store.Data.Wide ret)

/-- [seed_engine::firm::fit::singles]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.singles_loop.body
  (field : firm.fit.Field) (y : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k1 ← Slice.index_usize y i
    let d ← firm.fit.Field.single field k1
    let out1 ← alloc.vec.Vec.push out d
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::singles]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.singles_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (y : Slice k.K) (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.fit.singles_loop.body field y iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::singles]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.singles
  (field : firm.fit.Field) (y : Slice k.K) :
  Result (alloc.vec.Vec store.Data)
  := do
  let i := Slice.len y
  firm.fit.singles_loop { start := 0#usize, «end» := i } field y
    (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::fit::{seed_engine::firm::fit::Field}::lane]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.lane (self : firm.fit.Field) : Result program.Ring := do
  match self with
  | firm.fit.Field.Big _ => ok program.Ring.K
  | firm.fit.Field.Long => ok program.Ring.Residue
  | firm.fit.Field.Short => ok program.Ring.Short
  | firm.fit.Field.Large => ok program.Ring.Large

/-- [seed_engine::firm::fit::bit_of_planes]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.bit_of_planes_loop.body
  (x : Slice Std.U64) (w : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (small1 : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small1)
  | some c =>
    let i ← c * w
    let i1 ← «at» / 64#usize
    let i2 ← i + i1
    let i3 ← Slice.index_usize x i2
    let i4 ← «at» % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (UScalar.cast .U8 i6)
    let i8 ← i7 <<< c
    let small2 ← lift (small1 ||| i8)
    ok (cont (iter1, small2))

/-- [seed_engine::firm::fit::bit_of_planes]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.bit_of_planes_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (w : Std.Usize)
  («at» : Std.Usize) (small1 : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, small2) => firm.fit.bit_of_planes_loop.body x w «at» iter1
      small2)
    (iter, small1)

/-- [seed_engine::firm::fit::bit_of_planes]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.bit_of_planes
  (e : small.Small) (x : Slice Std.U64) (w : Std.Usize) («at» : Std.Usize) :
  Result k.K
  := do
  let small1 ←
    firm.fit.bit_of_planes_loop { start := 0#usize, «end» := e.m } x w «at»
      0#u8
  k.K.embed e small1

/-- [seed_engine::firm::fit::wide]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.wide (x : Std.U64) : Result k.K := do
  ok (Array.make 4#usize [ x, 0#u64, 0#u64, 0#u64 ])

/-- [seed_engine::firm::fit::number]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.number (x : Std.U32) : Result k.K := do
  let i ← lift (UScalar.cast .U64 x)
  ok (Array.make 4#usize [ i, 0#u64, 0#u64, 0#u64 ])

/-- [seed_engine::firm::fit::coordinate]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.coordinate
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (x : store.Data) («at» : Std.Usize) :
  Result k.K
  := do
  match ring with
  | program.Ring.Bit =>
    let s ← keys.Terms.small terms1
    let s1 ← store.Data.words x
    let i ← core.num.Usize.div_ceil count 64#usize
    firm.fit.bit_of_planes s s1 i «at»
  | program.Ring.Residue =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.K => let s ← store.Data.k x
                      Slice.index_usize s «at»
  | program.Ring.F =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.Z _ =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.L _ =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.P =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.Six =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.Short =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.P26 =>
    let v ← firm.fit.flat x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    firm.fit.number i
  | program.Ring.Large =>
    let v ← firm.fit.words x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        «at»
    firm.fit.wide i
  | program.Ring.Large6 =>
    let v ← firm.fit.words x
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        «at»
    firm.fit.wide i

/-- [seed_engine::firm::fit::coordinates]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.coordinates_loop.body
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (points : Slice store.Data) (part : Std.U32) («at» : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i2 ← part >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let d ← Slice.index_usize points i
      let k1 ← firm.fit.coordinate terms1 ring count d «at»
      let out1 ← alloc.vec.Vec.push out k1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::fit::coordinates]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.coordinates_loop
  (iter : core.ops.range.Range Std.Usize) (terms1 : keys.Terms)
  (ring : program.Ring) (count : Std.Usize) (points : Slice store.Data)
  (part : Std.U32) («at» : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => firm.fit.coordinates_loop.body terms1 ring count
      points part «at» all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::coordinates]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.coordinates
  (terms1 : keys.Terms) (p : (program.Ring × Std.Usize)) (holders : Std.U32)
  (points : Slice store.Data) (part : Std.U32) («at» : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  let (ring, count) := p
  let all ← program.members holders
  let i := alloc.vec.Vec.len all
  firm.fit.coordinates_loop { start := 0#usize, «end» := i } terms1 ring count
    points part «at» all (alloc.vec.Vec.new k.K)

/-- [seed_engine::firm::fit::bit_of_point]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.bit_of_point_loop.body
  (gap : Slice Std.U64) (t : Std.U32) (count : Std.Usize) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (small1 : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small1)
  | some c =>
    let i ← c * count
    let i1 ← i + lane
    let i2 ← Slice.index_usize gap i1
    let i3 ← i2 >>> t
    let i4 ← lift (i3 &&& 1#u64)
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← i5 <<< c
    let small2 ← lift (small1 ||| i6)
    ok (cont (iter1, small2))

/-- [seed_engine::firm::fit::bit_of_point]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.bit_of_point_loop
  (iter : core.ops.range.Range Std.Usize) (gap : Slice Std.U64) (t : Std.U32)
  (count : Std.Usize) (lane : Std.Usize) (small1 : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, small2) => firm.fit.bit_of_point_loop.body gap t count lane
      iter1 small2)
    (iter, small1)

/-- [seed_engine::firm::fit::bit_of_point]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.bit_of_point
  (e : small.Small) (gap : Slice Std.U64) (t : Std.U32) (count : Std.Usize)
  (lane : Std.Usize) :
  Result k.K
  := do
  let small1 ←
    firm.fit.bit_of_point_loop { start := 0#usize, «end» := e.m } gap t count
      lane 0#u8
  k.K.embed e small1

/-- [seed_engine::firm::fit::bit_of_whole]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.bit_of_whole_loop.body
  (gap : Slice Std.U64) (t : Std.U32) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let i ← 256#usize * lane
    let i1 ← i + c
    let i2 ← Slice.index_usize gap i1
    let i3 ← i2 >>> t
    let i4 ← lift (i3 &&& 1#u64)
    let i5 ← c % 64#usize
    let i6 ← i4 <<< i5
    let i7 ← c / 64#usize
    let i8 ← Array.index_usize x i7
    let i9 ← lift (i8 ||| i6)
    let a ← Array.update x i7 i9
    ok (cont (iter1, a))

/-- [seed_engine::firm::fit::bit_of_whole]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.bit_of_whole_loop
  (iter : core.ops.range.Range Std.Usize) (gap : Slice Std.U64) (t : Std.U32)
  (lane : Std.Usize) (x : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, x1) => firm.fit.bit_of_whole_loop.body gap t lane iter1 x1)
    (iter, x)

/-- [seed_engine::firm::fit::bit_of_whole]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.bit_of_whole
  (gap : Slice Std.U64) (t : Std.U32) (lane : Std.Usize) : Result k.K := do
  let x := Array.repeat 4#usize 0#u64
  let x1 ←
    firm.fit.bit_of_whole_loop { start := 0#usize, «end» := 256#usize } gap t
      lane x
  ok x1

/-- [seed_engine::firm::fit::last_in]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.last_in_loop.body
  (gap : Slice Std.U64) (t : Std.U32) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (whole : Bool) (lane : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some l =>
    let i ← Slice.index_usize gap l
    let i1 ← i >>> t
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      if whole
      then let lane1 ← l / 256#usize
           ok (cont (iter1, true, lane1))
      else let lane1 ← l % count
           ok (cont (iter1, false, lane1))
    else ok (cont (iter1, whole, lane))

/-- [seed_engine::firm::fit::last_in]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.last_in_loop
  (iter : core.ops.range.Range Std.Usize) (gap : Slice Std.U64) (t : Std.U32)
  (whole : Bool) (count : Std.Usize) (lane : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, whole1, lane1) => firm.fit.last_in_loop.body gap t count iter1
      whole1 lane1)
    (iter, whole, lane)

/-- [seed_engine::firm::fit::last_in]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.last_in
  (gap : Slice Std.U64) (t : Std.U32) (whole : Bool) (count : Std.Usize)
  (lane : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len gap
  firm.fit.last_in_loop { start := 0#usize, «end» := i } gap t whole count lane

/-- [seed_engine::firm::fit::last_lane]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.last_lane_loop.body
  (gaps : Slice (alloc.vec.Vec Std.U64)) (t : Std.U32) (whole : Bool)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lane : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i =>
    let v ← Slice.index_usize gaps i
    let s := alloc.vec.Vec.deref v
    let lane1 ← firm.fit.last_in s t whole count lane
    ok (cont (iter1, lane1))

/-- [seed_engine::firm::fit::last_lane]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.last_lane_loop
  (iter : core.ops.range.Range Std.Usize)
  (gaps : Slice (alloc.vec.Vec Std.U64)) (t : Std.U32) (whole : Bool)
  (count : Std.Usize) (lane : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, lane1) => firm.fit.last_lane_loop.body gaps t whole count
      iter1 lane1)
    (iter, lane)

/-- [seed_engine::firm::fit::last_lane]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.last_lane
  (gaps : Slice (alloc.vec.Vec Std.U64)) (t : Std.U32) (whole : Bool)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len gaps
  firm.fit.last_lane_loop { start := 0#usize, «end» := i } gaps t whole count
    0#usize

/-- [seed_engine::firm::fit::first]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.first_loop.body
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i2 ← 1#u32 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::first]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.first_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => firm.fit.first_loop.body all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::first]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.first (set : Std.U32) (count : Std.Usize) : Result Std.U32 := do
  let all ← program.members set
  let i := alloc.vec.Vec.len all
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize count i
  firm.fit.first_loop { start := 0#usize, «end» := i1 } all 0#u32

/-- [seed_engine::firm::fit::less]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.less_loop.body
  (there : Slice Std.U64) (bits : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (gap : Slice Std.U64) (any : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.U64) (Std.U64 × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (any, gap))
  | some l =>
    let i ← Slice.index_usize gap l
    let i1 ← Slice.index_usize there l
    let i2 ← lift (core.num.U64.wrapping_sub i i1)
    let x ← lift (i2 &&& bits)
    let s ← Slice.update gap l x
    let any1 ← lift (any ||| x)
    ok (cont (iter1, s, any1))

/-- [seed_engine::firm::fit::less]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.less_loop
  (iter : core.ops.range.Range Std.Usize) (gap : Slice Std.U64)
  (there : Slice Std.U64) (bits : Std.U64) (any : Std.U64) :
  Result (Std.U64 × (Slice Std.U64))
  := do
  loop
    (fun (iter1, gap1, any1) => firm.fit.less_loop.body there bits iter1 gap1
      any1)
    (iter, gap, any)

/-- [seed_engine::firm::fit::less]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.less
  (gap : Slice Std.U64) (there : Slice Std.U64) (bits : Std.U64)
  (any : Std.U64) :
  Result (Std.U64 × (Slice Std.U64))
  := do
  let i := Slice.len gap
  firm.fit.less_loop { start := 0#usize, «end» := i } gap there bits any

/-- [seed_engine::firm::fit::gaps]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.gaps_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (ring : program.Ring) (holders : Std.U32)
  (points : Slice store.Data) (part : Std.U32) (all : alloc.vec.Vec Std.Usize)
  (panel : Std.U32) (bits : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × Std.U64) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, any))
  | some i3 =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i3
    let i5 ← part >>> i4
    let i6 ← lift (i5 &&& 1#u32)
    if i6 = 1#u32
    then
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i3
      let d ←
        firm.fit.through_wide
          { n := i, f := i1, holders := a, long := l, slots := i2 } ring
          holders points panel (firm.fit.At.Holder i7)
      let there ← firm.fit.words d
      let d1 ← Slice.index_usize points i3
      let gap ← firm.fit.words d1
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut gap)
      let s1 := alloc.vec.Vec.deref there
      let (any1, s2) ← firm.fit.less s s1 bits any
      let gap1 := deref_mut_back s2
      let out1 ← alloc.vec.Vec.push out gap1
      ok (cont (iter1, out1, any1))
    else ok (cont (iter1, out, any))

/-- [seed_engine::firm::fit::gaps]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.gaps_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (ring : program.Ring) (holders : Std.U32) (points : Slice store.Data)
  (part : Std.U32) (all : alloc.vec.Vec Std.Usize) (panel : Std.U32)
  (bits : Std.U64) (out : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (any : Std.U64) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.U64)
  := do
  loop
    (fun (iter1, out1, any1) => firm.fit.gaps_loop.body i i1 a l i2 ring
      holders points part all panel bits iter1 out1 any1)
    (iter, out, any)

/-- [seed_engine::firm::fit::gaps]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.gaps
  (terms1 : keys.Terms) (ring : program.Ring) (holders : Std.U32)
  (points : Slice store.Data) (part : Std.U32) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.U64)
  := do
  let all ← program.members holders
  let i ← terms1.f + 1#usize
  let panel ← firm.fit.first part i
  let bits ← firm.fit.mask ring 0#u64
  let i1 := alloc.vec.Vec.len all
  firm.fit.gaps_loop { start := 0#usize, «end» := i1 } terms1.n terms1.f
    terms1.holders terms1.long terms1.slots ring holders points part all panel
    bits (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)) 0#u64

/-- [seed_engine::firm::fit::level]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.level_loop.body
  (count : Std.Usize) (e : small.Small)
  (gaps : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (t : Std.U32)
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize) (whole : Bool)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    k.K)) (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if whole
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) gaps i
      let s := alloc.vec.Vec.deref v
      let k1 ← firm.fit.bit_of_whole s t lane
      let out1 ← alloc.vec.Vec.push out k1
      ok (cont (iter1, true, out1))
    else
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) gaps i
      let s := alloc.vec.Vec.deref v
      let k1 ← firm.fit.bit_of_point e s t count lane
      let out1 ← alloc.vec.Vec.push out k1
      ok (cont (iter1, false, out1))

/-- [seed_engine::firm::fit::level]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.level_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (e : small.Small)
  (gaps : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (t : Std.U32) (whole : Bool)
  (out : alloc.vec.Vec k.K) (lane : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, whole1, out1) => firm.fit.level_loop.body count e gaps t lane
      iter1 whole1 out1)
    (iter, whole, out)

/-- [seed_engine::firm::fit::level]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.level
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) (part : Std.U32) :
  Result (alloc.vec.Vec k.K)
  := do
  let e ← keys.Terms.small terms1
  let (gaps, any) ← firm.fit.gaps terms1 ring holders points part
  let i ← core.num.U64.trailing_zeros any
  let t ← i % 64#u32
  let whole ← program.Ring.whole ring
  let s := alloc.vec.Vec.deref gaps
  let lane ← firm.fit.last_lane s t whole count
  let i1 := alloc.vec.Vec.len gaps
  firm.fit.level_loop { start := 0#usize, «end» := i1 } count e gaps t whole
    (alloc.vec.Vec.new k.K) lane

/-- [seed_engine::firm::fit::values]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.values
  (terms1 : keys.Terms) (p : (program.Ring × Std.Usize)) (holders : Std.U32)
  (points : Slice store.Data) (part : Std.U32) («at» : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  let (ring, count) := p
  let b : Bool ←
    match ring with
    | program.Ring.Bit => ok false
    | program.Ring.Residue => ok false
    | program.Ring.K => ok false
    | program.Ring.F => ok false
    | program.Ring.Z _ => ok true
    | program.Ring.L _ => ok true
    | program.Ring.P => ok false
    | program.Ring.Six => ok false
    | program.Ring.Short => ok false
    | program.Ring.P26 => ok false
    | program.Ring.Large => ok false
    | program.Ring.Large6 => ok false
  if b
  then
    let y ← firm.fit.level terms1 ring count holders points part
    let b1 ← alloc.vec.Vec.is_empty Global y
    if b1
    then firm.fit.coordinates terms1 p holders points part «at»
    else ok y
  else firm.fit.coordinates terms1 p holders points part «at»

/-- [seed_engine::firm::fit::{seed_engine::firm::fit::Field}::mul]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.mul
  (self : firm.fit.Field) (a : k.K) (b : k.K) : Result k.K := do
  match self with
  | firm.fit.Field.Big _ => k.K.times a b
  | firm.fit.Field.Long =>
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize b 0#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← mldsa.ring.mul i1 i3
    firm.fit.number i4
  | firm.fit.Field.Short =>
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize b 0#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← fp.mul i1 i3
    firm.fit.number i4
  | firm.fit.Field.Large =>
    let i ← Array.index_usize a 0#usize
    let i1 ← Array.index_usize b 0#usize
    let i2 ← large.mul i i1
    firm.fit.wide i2

/-- [seed_engine::firm::fit::{seed_engine::firm::fit::Field}::sub]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.sub
  (self : firm.fit.Field) (a : k.K) (b : k.K) : Result k.K := do
  match self with
  | firm.fit.Field.Big _ => k.K.plus a b
  | firm.fit.Field.Long =>
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize b 0#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← mldsa.ring.sub i1 i3
    firm.fit.number i4
  | firm.fit.Field.Short =>
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize b 0#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← fp.sub i1 i3
    firm.fit.number i4
  | firm.fit.Field.Large =>
    let i ← Array.index_usize a 0#usize
    let i1 ← Array.index_usize b 0#usize
    let i2 ← large.sub i i1
    firm.fit.wide i2

/-- [seed_engine::firm::fit::equation]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.equation_loop.body
  (field : firm.fit.Field) (powers : Slice k.K) (y : k.K)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some d =>
    let k1 ← Slice.index_usize powers d
    let k2 ← firm.fit.Field.mul field y k1
    let k3 ← firm.fit.Field.sub field k.K.ZERO k2
    let row1 ← alloc.vec.Vec.push row k3
    ok (cont (iter1, row1))

/-- [seed_engine::firm::fit::equation]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.equation_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (powers : Slice k.K) (y : k.K) (row : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, row1) => firm.fit.equation_loop.body field powers y iter1
      row1)
    (iter, row)

/-- [seed_engine::firm::fit::equation]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.equation
  (field : firm.fit.Field) (powers : Slice k.K) (y : k.K) (errors : Std.Usize)
  :
  Result (alloc.vec.Vec k.K)
  := do
  let row ← alloc.slice.Slice.to_vec k.K.Insts.CoreCloneClone powers
  let row1 ←
    firm.fit.equation_loop { start := 0#usize, «end» := errors } field powers y
      row
  let k1 ← Slice.index_usize powers errors
  let k2 ← firm.fit.Field.mul field y k1
  alloc.vec.Vec.push row1 k2

/-- [seed_engine::firm::fit::powers]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.powers_loop.body
  (field : firm.fit.Field) (x : k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let last ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) out i
    let k1 ← firm.fit.Field.mul field last x
    let out1 ← alloc.vec.Vec.push out k1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::powers]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.powers_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field) (x : k.K)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => firm.fit.powers_loop.body field x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::powers]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.powers
  (field : firm.fit.Field) (x : k.K) (d : Std.Usize) :
  Result (alloc.vec.Vec k.K)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ k.K.ONE ] : Array k.K
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  firm.fit.powers_loop { start := 0#usize, «end» := d } field x ret

/-- [seed_engine::firm::fit::{seed_engine::firm::fit::Field}::holder]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.holder
  (self : firm.fit.Field) (j : Std.Usize) : Result k.K := do
  match self with
  | firm.fit.Field.Big e =>
    let i ← lift (UScalar.cast .U8 j)
    let i1 ← i + 1#u8
    k.K.embed e i1
  | firm.fit.Field.Long =>
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    firm.fit.number i1
  | firm.fit.Field.Short =>
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    firm.fit.number i1
  | firm.fit.Field.Large =>
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    firm.fit.number i1

/-- [seed_engine::firm::fit::equations]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.equations_loop.body
  (field : firm.fit.Field) (f : Std.Usize) (holders : Slice Std.Usize)
  (y : Slice k.K) (errors : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec k.K))
  (all : alloc.vec.Vec (alloc.vec.Vec k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec k.K)) × (alloc.vec.Vec (alloc.vec.Vec k.K))) ((alloc.vec.Vec
    (alloc.vec.Vec k.K)) × (alloc.vec.Vec (alloc.vec.Vec k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, all))
  | some i =>
    let i1 ← Slice.index_usize holders i
    let k1 ← firm.fit.Field.holder field i1
    let i2 ← f + errors
    let these ← firm.fit.powers field k1 i2
    let s := alloc.vec.Vec.deref these
    let k2 ← Slice.index_usize y i
    let v ← firm.fit.equation field s k2 errors
    let rows1 ← alloc.vec.Vec.push rows v
    let all1 ← alloc.vec.Vec.push all these
    ok (cont (iter1, rows1, all1))

/-- [seed_engine::firm::fit::equations]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.equations_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (f : Std.Usize) (holders : Slice Std.Usize) (y : Slice k.K)
  (errors : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec k.K))
  (all : alloc.vec.Vec (alloc.vec.Vec k.K)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec k.K)) × (alloc.vec.Vec (alloc.vec.Vec
    k.K)))
  := do
  loop
    (fun (iter1, rows1, all1) => firm.fit.equations_loop.body field f holders y
      errors iter1 rows1 all1)
    (iter, rows, all)

/-- [seed_engine::firm::fit::equations]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.equations
  (field : firm.fit.Field) (f : Std.Usize) (holders : Slice Std.Usize)
  (y : Slice k.K) (errors : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec k.K)) × (alloc.vec.Vec (alloc.vec.Vec
    k.K)))
  := do
  let i := Slice.len holders
  firm.fit.equations_loop { start := 0#usize, «end» := i } field f holders y
    errors (alloc.vec.Vec.new (alloc.vec.Vec k.K)) (alloc.vec.Vec.new
    (alloc.vec.Vec k.K))

/-- [seed_engine::firm::fit::unmarked_at]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.unmarked_at_loop.body
  (field : firm.fit.Field) (found : Slice k.K) («from» : Std.Usize)
  (powers : Slice k.K) (iter : core.ops.range.Range Std.Usize) (minus : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done minus)
  | some d =>
    let i ← «from» + d
    let k1 ← Slice.index_usize found i
    let k2 ← Slice.index_usize powers d
    let k3 ← firm.fit.Field.mul field k1 k2
    let minus1 ← firm.fit.Field.sub field minus k3
    ok (cont (iter1, minus1))

/-- [seed_engine::firm::fit::unmarked_at]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.unmarked_at_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (found : Slice k.K) («from» : Std.Usize) (powers : Slice k.K) (minus : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, minus1) => firm.fit.unmarked_at_loop.body field found «from»
      powers iter1 minus1)
    (iter, minus)

/-- [seed_engine::firm::fit::unmarked_at]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.unmarked_at
  (field : firm.fit.Field) (found : Slice k.K) («from» : Std.Usize)
  (powers : Slice k.K) (errors : Std.Usize) :
  Result Bool
  := do
  let k1 ← Slice.index_usize powers errors
  let minus ← firm.fit.Field.sub field k.K.ZERO k1
  let minus1 ←
    firm.fit.unmarked_at_loop { start := 0#usize, «end» := errors } field found
      «from» powers minus
  let a := Array.repeat 4#usize 0#u64
  core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 minus1 a

/-- [seed_engine::firm::fit::less_times]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.less_times_loop.body
  (field : firm.fit.Field) (lead : Slice k.K) («by» : k.K)
  (iter : core.ops.range.Range Std.Usize) (row : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k1 =>
    let x ← Slice.index_usize row k1
    let k2 ← Slice.index_usize lead k1
    let y ← firm.fit.Field.mul field «by» k2
    let k3 ← firm.fit.Field.sub field x y
    let s ← Slice.update row k1 k3
    ok (cont (iter1, s))

/-- [seed_engine::firm::fit::less_times]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.less_times_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (row : Slice k.K) (lead : Slice k.K) («by» : k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, row1) => firm.fit.less_times_loop.body field lead «by» iter1
      row1)
    (iter, row)

/-- [seed_engine::firm::fit::less_times]:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.less_times
  (field : firm.fit.Field) (row : Slice k.K) (lead : Slice k.K) («by» : k.K)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice k.K)
  := do
  firm.fit.less_times_loop { start := «from», «end» := «to» } field row lead
    «by»

/-- [seed_engine::firm::fit::subtract]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.subtract
  (field : firm.fit.Field) (row : Slice k.K) (lead : Slice k.K) (leads : Bool)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice k.K)
  := do
  let factor ← Slice.index_usize row «from»
  if leads
  then firm.fit.less_times field row lead factor «from» «from»
  else firm.fit.less_times field row lead factor «from» «to»

/-- [seed_engine::firm::fit::clear]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.clear_loop.body
  (field : firm.fit.Field) (lead : Slice k.K) (next : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (alloc.vec.Vec k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    k.K))) (Slice (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some other =>
    let (v, index_mut_back) ← Slice.index_mut_usize rows other
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← firm.fit.subtract field s lead (other = next) «from» «to»
    let v1 := deref_mut_back s1
    let s2 := index_mut_back v1
    ok (cont (iter1, s2))

/-- [seed_engine::firm::fit::clear]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.clear_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (rows : Slice (alloc.vec.Vec k.K)) (lead : Slice k.K) (next : Std.Usize)
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, rows1) => firm.fit.clear_loop.body field lead next «from» «to»
      iter1 rows1)
    (iter, rows)

/-- [seed_engine::firm::fit::clear]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.clear
  (field : firm.fit.Field) (rows : Slice (alloc.vec.Vec k.K))
  (lead : Slice k.K) (next : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  :
  Result (Slice (alloc.vec.Vec k.K))
  := do
  let i := Slice.len rows
  firm.fit.clear_loop { start := 0#usize, «end» := i } field rows lead next
    «from» «to»

/-- [seed_engine::firm::fit::scale]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.scale_loop.body
  (field : firm.fit.Field) («by» : k.K) (iter : core.ops.range.Range Std.Usize)
  (row : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k1 =>
    let x ← Slice.index_usize row k1
    let k2 ← firm.fit.Field.mul field x «by»
    let s ← Slice.update row k1 k2
    ok (cont (iter1, s))

/-- [seed_engine::firm::fit::scale]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.scale_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (row : Slice k.K) («by» : k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, row1) => firm.fit.scale_loop.body field «by» iter1 row1)
    (iter, row)

/-- [seed_engine::firm::fit::scale]:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.scale
  (field : firm.fit.Field) (row : Slice k.K) («by» : k.K) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (Slice k.K)
  := do
  firm.fit.scale_loop { start := «from», «end» := «to» } field row «by»

/-- [seed_engine::firm::fit::{seed_engine::firm::fit::Field}::inverse]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.inverse (self : firm.fit.Field) (a : k.K) : Result k.K := do
  match self with
  | firm.fit.Field.Big _ => k.K.inverse a
  | firm.fit.Field.Long =>
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← fq.inverse i1
    firm.fit.number i2
  | firm.fit.Field.Short =>
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← fp.inverse i1
    firm.fit.number i2
  | firm.fit.Field.Large =>
    let i ← Array.index_usize a 0#usize
    let i1 ← large.inverse i
    firm.fit.wide i1

/-- [seed_engine::firm::fit::eliminate]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.eliminate
  (field : firm.fit.Field) (rows : Slice (alloc.vec.Vec k.K))
  (p : (Std.Usize × Std.Usize)) (c : Std.Usize) (width : Std.Usize) :
  Result (Slice (alloc.vec.Vec k.K))
  := do
  let (next, r) := p
  let rows1 ← core.slice.Slice.swap rows next r
  let v ← Slice.index_usize rows1 next
  let k1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) v c
  let inverse ← firm.fit.Field.inverse field k1
  let (v1, index_mut_back) ← Slice.index_mut_usize rows1 next
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let i ← width + 1#usize
  let s1 ← firm.fit.scale field s inverse c i
  let v2 := deref_mut_back s1
  let rows2 := index_mut_back v2
  let v3 ← Slice.index_usize rows2 next
  let lead ← alloc.vec.CloneVec.clone k.K.Insts.CoreCloneClone v3
  let s2 := alloc.vec.Vec.deref lead
  let i1 ← width + 1#usize
  firm.fit.clear field rows2 s2 next c i1

/-- [seed_engine::firm::fit::zero_at]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.zero_at
  (rows : Slice (alloc.vec.Vec k.K)) (r : Std.Usize) (c : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len rows
  if r < i
  then
    let v ← Slice.index_usize rows r
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) v c
    let a := Array.repeat 4#usize 0#u64
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 k1 a
  else ok false

/-- [seed_engine::firm::fit::pivot]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.pivot_loop.body
  (rows : Slice (alloc.vec.Vec k.K)) (c : Std.Usize) (r : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let b ← firm.fit.zero_at rows r c
  if b
  then let r1 ← r + 1#usize
       ok (cont r1)
  else ok (done r)

/-- [seed_engine::firm::fit::pivot]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.pivot_loop
  (rows : Slice (alloc.vec.Vec k.K)) (r : Std.Usize) (c : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun r1 => firm.fit.pivot_loop.body rows c r1)
    r

/-- [seed_engine::firm::fit::pivot]:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.pivot
  (rows : Slice (alloc.vec.Vec k.K)) (r : Std.Usize) (c : Std.Usize) :
  Result Std.Usize
  := do
  firm.fit.pivot_loop rows r c

/-- [seed_engine::firm::fit::echelon]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.echelon_loop.body
  (field : firm.fit.Field) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (alloc.vec.Vec k.K))
  (pivots : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    k.K)) × (alloc.vec.Vec Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) ×
    (Slice (alloc.vec.Vec k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pivots, rows))
  | some c =>
    let r ← firm.fit.pivot rows next c
    let i := Slice.len rows
    if r < i
    then
      let rows1 ← firm.fit.eliminate field rows (next, r) c width
      let pivots1 ← alloc.vec.Vec.push pivots c
      let next1 ← next + 1#usize
      ok (cont (iter1, rows1, pivots1, next1))
    else ok (cont (iter1, rows, pivots, next))

/-- [seed_engine::firm::fit::echelon]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.echelon_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (rows : Slice (alloc.vec.Vec k.K)) (width : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (next : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (Slice (alloc.vec.Vec k.K)))
  := do
  loop
    (fun (iter1, rows1, pivots1, next1) => firm.fit.echelon_loop.body field
      width iter1 rows1 pivots1 next1)
    (iter, rows, pivots, next)

/-- [seed_engine::firm::fit::echelon]:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.echelon
  (field : firm.fit.Field) (rows : Slice (alloc.vec.Vec k.K))
  (width : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (Slice (alloc.vec.Vec k.K)))
  := do
  firm.fit.echelon_loop { start := 0#usize, «end» := width } field rows width
    (alloc.vec.Vec.new Std.Usize) 0#usize

/-- [seed_engine::firm::fit::solve]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.solve_loop.body
  (rows : Slice (alloc.vec.Vec k.K)) (width : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize rows i
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) v width
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pivots i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) out
        i1
    let out1 := index_mut_back k1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::solve]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.solve_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (alloc.vec.Vec k.K))
  (width : Std.Usize) (pivots : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => firm.fit.solve_loop.body rows width pivots iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::fit::solve]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.solve
  (field : firm.fit.Field) (rows : Slice (alloc.vec.Vec k.K)) :
  Result ((alloc.vec.Vec k.K) × (Slice (alloc.vec.Vec k.K)))
  := do
  let v ← Slice.index_usize rows 0#usize
  let i := alloc.vec.Vec.len v
  let width ← i - 1#usize
  let (pivots, rows1) ← firm.fit.echelon field rows width
  let out ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO width
  let i1 := alloc.vec.Vec.len pivots
  let out1 ←
    firm.fit.solve_loop { start := 0#usize, «end» := i1 } rows1 width pivots
      out
  ok (out1, rows1)

/-- [seed_engine::firm::fit::unmarked]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.unmarked_loop.body
  (field : firm.fit.Field) (f : Std.Usize) (holders : Slice Std.Usize)
  (errors : Std.Usize) (powers : alloc.vec.Vec (alloc.vec.Vec k.K))
  (found : alloc.vec.Vec k.K) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref found
    let i1 ← f + errors
    let i2 ← i1 + 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        k.K)) powers i
    let s1 := alloc.vec.Vec.deref v
    let b ← firm.fit.unmarked_at field s i2 s1 errors
    let i3 ← lift (UScalar.cast_fromBool .U32 b)
    let i4 ← Slice.index_usize holders i
    let i5 ← i3 <<< i4
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [seed_engine::firm::fit::unmarked]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.unmarked_loop
  (iter : core.ops.range.Range Std.Usize) (field : firm.fit.Field)
  (f : Std.Usize) (holders : Slice Std.Usize) (errors : Std.Usize)
  (powers : alloc.vec.Vec (alloc.vec.Vec k.K)) (found : alloc.vec.Vec k.K)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => firm.fit.unmarked_loop.body field f holders errors
      powers found iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::unmarked]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.unmarked
  (field : firm.fit.Field) (f : Std.Usize) (holders : Slice Std.Usize)
  (y : Slice k.K) (errors : Std.Usize) :
  Result Std.U32
  := do
  let (rows, powers) ← firm.fit.equations field f holders y errors
  let (s, _) ← lift (alloc.vec.Vec.deref_mut rows)
  let (found, _) ← firm.fit.solve field s
  let i := Slice.len holders
  firm.fit.unmarked_loop { start := 0#usize, «end» := i } field f holders
    errors powers found 0#u32

/-- [seed_engine::firm::fit::{seed_engine::firm::fit::Field}::of]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.of
  (terms1 : keys.Terms) (ring : program.Ring) : Result firm.fit.Field := do
  match ring with
  | program.Ring.Bit =>
    let s ← keys.Terms.small terms1
    ok (firm.fit.Field.Big s)
  | program.Ring.Residue => ok firm.fit.Field.Long
  | program.Ring.K => let s ← keys.Terms.small terms1
                      ok (firm.fit.Field.Big s)
  | program.Ring.F => ok firm.fit.Field.Long
  | program.Ring.Z _ =>
    let s ← keys.Terms.small terms1
    ok (firm.fit.Field.Big s)
  | program.Ring.L _ =>
    let s ← keys.Terms.small terms1
    ok (firm.fit.Field.Big s)
  | program.Ring.P => let s ← keys.Terms.small terms1
                      ok (firm.fit.Field.Big s)
  | program.Ring.Six =>
    let s ← keys.Terms.small terms1
    ok (firm.fit.Field.Big s)
  | program.Ring.Short => ok firm.fit.Field.Short
  | program.Ring.P26 => ok firm.fit.Field.Short
  | program.Ring.Large => ok firm.fit.Field.Large
  | program.Ring.Large6 => ok firm.fit.Field.Large

/-- [seed_engine::firm::fit::narrowed]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.narrowed
  (terms1 : keys.Terms) (p : (program.Ring × Std.Usize)) (holders : Std.U32)
  (points : Slice store.Data) (part : Std.U32) («at» : Std.Usize) :
  Result Std.U32
  := do
  let (ring, _) := p
  let field ← firm.fit.Field.of terms1 ring
  let these ← program.members part
  let y ← firm.fit.values terms1 p holders points part «at»
  let s := alloc.vec.Vec.deref y
  let single ← firm.fit.singles field s
  let s1 := alloc.vec.Vec.deref these
  let s2 := alloc.vec.Vec.deref y
  let i := alloc.vec.Vec.len these
  let i1 ← 2#usize * terms1.f
  let i2 ← i - i1
  let i3 ← i2 - 1#usize
  let i4 ← firm.fit.unmarked field terms1.f s1 s2 i3
  let i5 ← terms1.f + 1#usize
  let panel ← firm.fit.first i4 i5
  let r ← firm.fit.Field.lane field
  let s3 := alloc.vec.Vec.deref single
  firm.fit.on terms1 r part s3 panel

/-- [seed_engine::firm::fit::off]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.off
  (terms1 : keys.Terms) (p : (program.Ring × Std.Usize))
  (t : (Std.U32 × Std.U32 × Std.U32)) (points : Slice store.Data)
  (p1 : (Std.Usize × Std.Usize)) :
  Result (Option Std.Usize)
  := do
  let (ring, count) := p
  let (holders, part, panel) := t
  let (i, j) := p1
  let i1 ← lift (~~~ panel)
  let i2 ← lift (part &&& i1)
  let i3 ← i2 >>> j
  let i4 ← lift (i3 &&& 1#u32)
  if i4 = 0#u32
  then ok none
  else
    let d ←
      firm.fit.through terms1 ring count holders points panel
        (firm.fit.At.Holder j)
    let d1 ← Slice.index_usize points i
    firm.fit.differs ring count d d1

/-- [seed_engine::firm::fit::gap]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.gap_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) (part : Std.U32)
  (all : alloc.vec.Vec Std.Usize) (panel : Std.U32)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i3 =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i3
    let o1 ←
      firm.fit.off { n := i, f := i1, holders := a, long := l, slots := i2 }
        (ring, count) (holders, part, panel) points (i3, i4)
    match o1 with
    | none => ok (cont iter1)
    | some _ => ok (done o1)

/-- [seed_engine::firm::fit::gap]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.gap_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (ring : program.Ring) (count : Std.Usize) (holders : Std.U32)
  (points : Slice store.Data) (part : Std.U32) (all : alloc.vec.Vec Std.Usize)
  (panel : Std.U32) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => firm.fit.gap_loop.body i i1 a l i2 ring count holders points
      part all panel iter1)
    iter

/-- [seed_engine::firm::fit::gap]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.gap
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) (part : Std.U32) :
  Result (Option Std.Usize)
  := do
  let all ← program.members holders
  let i ← terms1.f + 1#usize
  let panel ← firm.fit.first part i
  let i1 := alloc.vec.Vec.len all
  firm.fit.gap_loop { start := 0#usize, «end» := i1 } terms1.n terms1.f
    terms1.holders terms1.long terms1.slots ring count holders points part all
    panel

/-- [seed_engine::firm::fit::agree]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.agree_loop.body
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) (good : Std.U32) :
  Result (ControlFlow Std.U32 (Option Std.U32))
  := do
  let i ← core.num.U32.count_ones good
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← 2#usize * terms1.f
  if i1 > i2
  then
    let o ← firm.fit.gap terms1 ring count holders points good
    match o with
    | none => ok (done (some good))
    | some «at» =>
      let good1 ←
        firm.fit.narrowed terms1 (ring, count) holders points good «at»
      ok (cont good1)
  else ok (done none)

/-- [seed_engine::firm::fit::agree]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.agree_loop
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) (good : Std.U32) :
  Result (Option Std.U32)
  := do
  loop
    (fun good1 => firm.fit.agree_loop.body terms1 ring count holders points
      good1)
    good

/-- [seed_engine::firm::fit::agree]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.agree
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) :
  Result (Option Std.U32)
  := do
  let i := Slice.len points
  let i1 ← core.num.U32.count_ones holders
  let i2 ← lift (UScalar.cast .Usize i1)
  if i != i2
  then ok none
  else firm.fit.agree_loop terms1 ring count holders points holders

/-- [seed_engine::firm::fit::kept]: loop body 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.fit.kept_loop.body
  (part : Std.U32) (points : Slice store.Data) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i2 ← part >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let d ← Slice.index_usize points i
      let d1 ← firm.mirror.copy d
      let out1 ← alloc.vec.Vec.push out d1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::fit::kept]: loop 0:
    Source: 'seed-engine/src/firm/fit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.fit.kept_loop
  (iter : core.ops.range.Range Std.Usize) (part : Std.U32)
  (points : Slice store.Data) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => firm.fit.kept_loop.body part points all iter1 out1)
    (iter, out)

/-- [seed_engine::firm::fit::kept]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.kept
  (holders : Std.U32) (part : Std.U32) (points : Slice store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  let all ← program.members holders
  let i := alloc.vec.Vec.len all
  firm.fit.kept_loop { start := 0#usize, «end» := i } part points all
    (alloc.vec.Vec.new store.Data)

/-- [seed_engine::firm::fit::read]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.read
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) («at» : firm.fit.At) :
  Result store.Data
  := do
  let i ← terms1.f + 1#usize
  let i1 ← firm.fit.first holders i
  firm.fit.through terms1 ring count holders points i1 «at»

/-- [seed_engine::firm::fit::{impl core::clone::Clone for seed_engine::firm::fit::At}::clone]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.At.Insts.CoreCloneClone.clone
  (self : firm.fit.At) : Result firm.fit.At := do
  ok self

/-- Trait implementation: [seed_engine::firm::fit::{impl core::clone::Clone for seed_engine::firm::fit::At}]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.At.Insts.CoreCloneClone : core.clone.Clone firm.fit.At := {
  clone := firm.fit.At.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::fit::{impl core::marker::Copy for seed_engine::firm::fit::At}]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.At.Insts.CoreMarkerCopy : core.marker.Copy firm.fit.At := {
  cloneInst := firm.fit.At.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::fit::{impl core::marker::StructuralPartialEq for seed_engine::firm::fit::At}]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.At.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.fit.At := {
}

/-- [seed_engine::firm::fit::{impl core::cmp::PartialEq<seed_engine::firm::fit::At> for seed_engine::firm::fit::At}::eq]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.At.Insts.CoreCmpPartialEqAt.eq
  (self : firm.fit.At) (other : firm.fit.At) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | firm.fit.At.Holder __self_0 =>
      match other with
      | firm.fit.At.Holder __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | firm.fit.At.Slot _ => fail panic
    | firm.fit.At.Slot __self_0 =>
      match other with
      | firm.fit.At.Holder _ => fail panic
      | firm.fit.At.Slot __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [seed_engine::firm::fit::{impl core::cmp::PartialEq<seed_engine::firm::fit::At> for seed_engine::firm::fit::At}]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
impl_def firm.fit.At.Insts.CoreCmpPartialEqAt : core.cmp.PartialEq firm.fit.At
  firm.fit.At := {
  eq := firm.fit.At.Insts.CoreCmpPartialEqAt.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.fit.At.Insts.CoreCmpPartialEqAt
}

/-- [seed_engine::firm::fit::{impl core::cmp::Eq for seed_engine::firm::fit::At}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.At.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.fit.At) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::fit::{impl core::cmp::Eq for seed_engine::firm::fit::At}]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.At.Insts.CoreCmpEq : core.cmp.Eq firm.fit.At := {
  partialEqInst := firm.fit.At.Insts.CoreCmpPartialEqAt
  assert_fields_are_eq := firm.fit.At.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::fit::{impl core::clone::Clone for seed_engine::firm::fit::Field}::clone]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.Field.Insts.CoreCloneClone.clone
  (self : firm.fit.Field) : Result firm.fit.Field := do
  ok self

/-- Trait implementation: [seed_engine::firm::fit::{impl core::clone::Clone for seed_engine::firm::fit::Field}]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.Field.Insts.CoreCloneClone : core.clone.Clone firm.fit.Field := {
  clone := firm.fit.Field.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::fit::{impl core::marker::Copy for seed_engine::firm::fit::Field}]
    Source: 'seed-engine/src/firm/fit.rs' -/
@[reducible]
def _root_.seed_engine.firm.fit.Field.Insts.CoreMarkerCopy : core.marker.Copy firm.fit.Field := {
  cloneInst := firm.fit.Field.Insts.CoreCloneClone
}

/-- [seed_engine::firm::fit::fits]:
    Source: 'seed-engine/src/firm/fit.rs' -/
def _root_.seed_engine.firm.fit.fits
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (holders : Std.U32) (points : Slice store.Data) :
  Result Bool
  := do
  let o ← firm.fit.gap terms1 ring count holders points holders
  ok (core.option.Option.is_none o)

end seed_engine
