-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Fq
import Rust.SeedEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::roots::picks]: loop body 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.picks_loop0.body
  {T : Type} (coreconvertIntoTU64Inst : core.convert.Into T Std.U64)
  (opened : Slice T) (modulus : Std.U64)
  (iter : core.ops.range.Range Std.Usize) («over» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let t ← Slice.index_usize opened i
    let i1 ← coreconvertIntoTU64Inst.into t
    ok (cont (iter1, «over» || (i1 >= modulus)))

/-- [seed_engine::roots::picks]: loop 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.picks_loop0
  {T : Type} (coreconvertIntoTU64Inst : core.convert.Into T Std.U64)
  (iter : core.ops.range.Range Std.Usize) (opened : Slice T)
  (modulus : Std.U64) («over» : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, over1) => roots.picks_loop0.body coreconvertIntoTU64Inst
      opened modulus iter1 over1)
    (iter, «over»)

/-- [seed_engine::roots::picks]: loop body 2:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.picks_loop1_loop0.body
  {T : Type} (coreconvertIntoTU64Inst : core.convert.Into T Std.U64)
  (opened : Slice T) (next : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len opened
  if next < i
  then
    let t ← Slice.index_usize opened next
    let i1 ← coreconvertIntoTU64Inst.into t
    if i1 = 0#u64
    then let next1 ← next + 1#usize
         ok (cont next1)
    else ok (done next)
  else ok (done next)

/-- [seed_engine::roots::picks]: loop 2:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.picks_loop1_loop0
  {T : Type} (coreconvertIntoTU64Inst : core.convert.Into T Std.U64)
  (opened : Slice T) (next : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun next1 => roots.picks_loop1_loop0.body coreconvertIntoTU64Inst opened
      next1)
    next

/-- [seed_engine::roots::picks]: loop body 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.picks_loop1.body
  {T : Type} (coreconvertIntoTU64Inst : core.convert.Into T Std.U64)
  (opened : Slice T) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (next : Std.Usize) (short : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize × Bool) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, short))
  | some i =>
    let t ← Slice.index_usize opened i
    let i1 ← coreconvertIntoTU64Inst.into t
    if i1 != 0#u64
    then
      let out1 ← alloc.vec.Vec.push out i
      ok (cont (iter1, out1, next, short))
    else
      let next1 ← roots.picks_loop1_loop0 coreconvertIntoTU64Inst opened next
      let i2 := Slice.len opened
      let out1 ← alloc.vec.Vec.push out next1
      let next2 ← next1 + 1#usize
      ok (cont (iter1, out1, next2, short || (next1 >= i2)))

/-- [seed_engine::roots::picks]: loop 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.picks_loop1
  {T : Type} (coreconvertIntoTU64Inst : core.convert.Into T Std.U64)
  (iter : core.ops.range.Range Std.Usize) (opened : Slice T)
  (out : alloc.vec.Vec Std.Usize) (next : Std.Usize) (short : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, next1, short1) => roots.picks_loop1.body
      coreconvertIntoTU64Inst opened iter1 out1 next1 short1)
    (iter, out, next, short)

/-- [seed_engine::roots::picks]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.picks
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coreconvertIntoTU64Inst
  : core.convert.Into T Std.U64) (opened : Slice T) (count : Std.Usize)
  (modulus : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize count
  let i := Slice.len opened
  let «over» ←
    roots.picks_loop0 coreconvertIntoTU64Inst { start := 0#usize, «end» := i }
      opened modulus false
  if «over»
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let (out1, short) ←
      roots.picks_loop1 coreconvertIntoTU64Inst
        { start := 0#usize, «end» := count } opened out count false
    if short
    then ok (core.result.Result.Err Abort.Test)
    else ok (core.result.Result.Ok out1)

/-- [seed_engine::roots::TWOS]
    Source: 'seed-engine/src/roots.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.roots.TWOS : Std.U32 := 1938117#u32

/-- [seed_engine::roots::{seed_engine::roots::Logs}::slot]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.Logs.slot (x : Std.U32) : Result Std.Usize := do
  let i ← lift (core.num.U32.wrapping_mul x 2654435761#u32)
  let i1 ← i >>> 17#i32
  ok (UScalar.cast .Usize i1)

/-- [seed_engine::roots::{seed_engine::roots::Logs}::new]: loop body 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.Logs.new_loop0_loop0.body
  (slots : alloc.vec.Vec Std.U16) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) slots
      «at»
  if i != 0#u16
  then
    let i1 ← «at» + 1#usize
    let i2 ← 1#usize <<< 15#i32
    let at1 ← i1 % i2
    ok (cont at1)
  else ok (done «at»)

/-- [seed_engine::roots::{seed_engine::roots::Logs}::new]: loop 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.Logs.new_loop0_loop0
  (slots : alloc.vec.Vec Std.U16) («at» : Std.Usize) : Result Std.Usize := do
  loop
    (fun at1 => roots.Logs.new_loop0_loop0.body slots at1)
    «at»

/-- [seed_engine::roots::{seed_engine::roots::Logs}::new]: loop body 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.Logs.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec Std.U32)
  (slots : alloc.vec.Vec Std.U16) (x : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U16) × Std.U32) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (powers, slots))
  | some e =>
    let «at» ← roots.Logs.slot x
    let at1 ← roots.Logs.new_loop0_loop0 slots «at»
    let i ← e + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        slots at1
    let i1 ← lift (UScalar.cast .U16 i)
    let powers1 ← alloc.vec.Vec.push powers x
    let x1 ← mldsa.ring.mul x roots.TWOS
    let slots1 := index_mut_back i1
    ok (cont (iter1, powers1, slots1, x1))

/-- [seed_engine::roots::{seed_engine::roots::Logs}::new]: loop 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.Logs.new_loop0
  (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec Std.U32)
  (slots : alloc.vec.Vec Std.U16) (x : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, powers1, slots1, x1) => roots.Logs.new_loop0.body iter1
      powers1 slots1 x1)
    (iter, powers, slots, x)

/-- [seed_engine::roots::{seed_engine::roots::Logs}::new]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.Logs.new : Result roots.Logs := do
  let powers := alloc.vec.Vec.with_capacity Std.U32 8192#usize
  let i ← 1#usize <<< 15#i32
  let slots ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i
  let (powers1, slots1) ←
    roots.Logs.new_loop0 { start := 0#usize, «end» := 8192#usize } powers slots
      1#u32
  ok { powers := powers1, slots := slots1 }

/-- [seed_engine::roots::{seed_engine::roots::Logs}::of]: loop body 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.Logs.of_loop.body
  (self : roots.Logs) (x : Std.U32) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec Std.U16) × Std.Usize))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      self.slots «at»
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 - 1#usize
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.powers i2
  if i3 != x
  then
    let i4 ← «at» + 1#usize
    let i5 ← 1#usize <<< 15#i32
    let at1 ← i4 % i5
    ok (cont at1)
  else ok (done (self.slots, «at»))

/-- [seed_engine::roots::{seed_engine::roots::Logs}::of]: loop 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.Logs.of_loop
  (self : roots.Logs) (x : Std.U32) («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U16) × Std.Usize)
  := do
  loop
    (fun at1 => roots.Logs.of_loop.body self x at1)
    «at»

/-- [seed_engine::roots::{seed_engine::roots::Logs}::of]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.Logs.of (self : roots.Logs) (x : Std.U32) : Result Std.Usize := do
  let «at» ← roots.Logs.slot x
  let (v, at1) ← roots.Logs.of_loop self x «at»
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v at1
  let i1 ← lift (UScalar.cast .Usize i)
  i1 - 1#usize

/-- [seed_engine::roots::powers]: loop body 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.powers_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out j
    let i2 ← mldsa.ring.mul i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out j
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::roots::powers]: loop 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.powers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => roots.powers_loop0_loop0.body iter1 out1)
    (iter, out)

/-- [seed_engine::roots::powers]: loop body 2:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.powers_loop0_loop1.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out j
    let i1 ← Slice.index_usize x j
    let i2 ← mldsa.ring.mul i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out j
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::roots::powers]: loop 2:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.powers_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => roots.powers_loop0_loop1.body x iter1 out1)
    (iter, out)

/-- [seed_engine::roots::powers]: loop body 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.powers_loop0.body
  (x : Slice Std.U32) (e : Std.U32) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (core.num.U32.leading_zeros e)
    let i2 ← 31#u32 - i1
    let i3 ← i2 - i
    let i4 ← e >>> i3
    let bit ← lift (i4 &&& 1#u32)
    let i5 := Slice.len x
    let out1 ← roots.powers_loop0_loop0 { start := 0#usize, «end» := i5 } out
    if bit = 1#u32
    then
      let i6 := Slice.len x
      let out2 ←
        roots.powers_loop0_loop1 { start := 0#usize, «end» := i6 } x out1
      ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [seed_engine::roots::powers]: loop 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.powers_loop0
  (iter : core.ops.range.Range Std.U32) (x : Slice Std.U32) (e : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => roots.powers_loop0.body x e iter1 out1)
    (iter, out)

/-- [seed_engine::roots::powers]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.powers
  (x : Slice Std.U32) (e : Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 x
  let i ← lift (core.num.U32.leading_zeros e)
  let i1 ← 32#u32 - i
  roots.powers_loop0 { start := 1#u32, «end» := i1 } x e out

/-- [seed_engine::roots::inverse_roots]: loop body 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.inverse_roots_loop.body
  (squares : Slice Std.U32) (logs : roots.Logs)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (odd : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, odd))
  | some i =>
    let i1 ← Slice.index_usize squares i
    if i1 != 0#u32
    then
      let i2 ← Slice.index_usize squares i
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
          i
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
          i
      let i5 ← mldsa.ring.mul i3 i4
      let i6 ← mldsa.ring.mul i2 i5
      let e ← roots.Logs.of logs i6
      let i7 ← e % 2#usize
      let odd1 ← lift (odd ||| i7)
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
          i
      let i9 ← e / 2#usize
      let i10 ← 8192#usize - i9
      let i11 ← i10 % 8192#usize
      let i12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          logs.powers i11
      let inverse ← mldsa.ring.mul i8 i12
      let i13 ← Slice.index_usize squares i
      let i14 ← mldsa.ring.mul i13 inverse
      let i15 ← mldsa.ring.Q / 2#u32
      let inverse1 ← if i14 > i15
                     then mldsa.ring.Q - inverse
                     else ok inverse
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out i
      let out1 := index_mut_back inverse1
      ok (cont (iter1, out1, odd1))
    else ok (cont (iter1, out, odd))

/-- [seed_engine::roots::inverse_roots]: loop 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.inverse_roots_loop
  (iter : core.ops.range.Range Std.Usize) (squares : Slice Std.U32)
  (logs : roots.Logs) (out : alloc.vec.Vec Std.U32) (odd : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, odd1) => roots.inverse_roots_loop.body squares logs
      iter1 out1 odd1)
    (iter, out, odd)

/-- [seed_engine::roots::inverse_roots]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.inverse_roots
  (squares : Slice Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let logs ← roots.Logs.new
  let out ← roots.powers squares 511#u32
  let i := Slice.len squares
  let (out1, odd) ←
    roots.inverse_roots_loop { start := 0#usize, «end» := i } squares logs out
      0#usize
  if odd = 1#usize
  then ok (core.result.Result.Err Abort.Test)
  else ok (core.result.Result.Ok out1)

/-- [seed_engine::roots::bits]: loop body 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.bits_loop.body
  (points : Slice Std.U32) (pick1 : alloc.vec.Vec Std.Usize)
  (inverse : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i2 ← Slice.index_usize points i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        inverse i3
    let sign ← mldsa.ring.mul i2 i4
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i5 ← mldsa.ring.add sign 1#u32
    let i6 ← core.num.U32.div_ceil mldsa.ring.Q 2#u32
    let i7 ← mldsa.ring.mul i5 i6
    let v1 ← alloc.vec.Vec.push v i7
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [seed_engine::roots::bits]: loop 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.bits_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (pick1 : alloc.vec.Vec Std.Usize) (inverse : alloc.vec.Vec Std.U32)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => roots.bits_loop.body points pick1 inverse iter1 out1)
    (iter, out)

/-- [seed_engine::roots::bits]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.bits
  (points : Slice Std.U32) (squares : Slice Std.U32) (count : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) Abort)
  := do
  let i := Slice.len points
  let i1 := Slice.len squares
  massert (i = i1)
  let i2 := Slice.len points
  massert (count <= i2)
  let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let r ←
    roots.picks core.marker.CopyU32 (core.convert.IntoFrom
      core.convert.FromU64U32) squares count i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← roots.inverse_roots squares
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v := alloc.vec.Vec.with_capacity Std.U32 count
      let out ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let out1 ←
        roots.bits_loop { start := 0#usize, «end» := count } points val val1
          out
      ok (core.result.Result.Ok out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (core.convert.FromSame Abort)
      residual

/-- [seed_engine::roots::thirds]: loop body 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.thirds_loop0.body
  (cubes : Slice Std.U32) (inverse : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (wrong : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        inverse i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        inverse i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        inverse i
    let i4 ← mldsa.ring.mul i2 i3
    let cube ← mldsa.ring.mul i1 i4
    let i5 ← Slice.index_usize cubes i
    let b : Bool ←
      if i5 != 0#u32
      then
        do
        let i6 ← Slice.index_usize cubes i
        let i7 ← mldsa.ring.mul cube i6
        ok (i7 != 1#u32)
      else ok false
    ok (cont (iter1, wrong || b))

/-- [seed_engine::roots::thirds]: loop 0:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.thirds_loop0
  (iter : core.ops.range.Range Std.Usize) (cubes : Slice Std.U32)
  (inverse : alloc.vec.Vec Std.U32) (wrong : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, wrong1) => roots.thirds_loop0.body cubes inverse iter1 wrong1)
    (iter, wrong)

/-- [seed_engine::roots::thirds]: loop body 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop_body]
def _root_.seed_engine.roots.thirds_loop1.body
  (points : Slice Std.U32) (kept : Slice Std.U32)
  (pick1 : alloc.vec.Vec Std.Usize) (inverse : alloc.vec.Vec Std.U32)
  (scale : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        inverse i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i3 ← Slice.index_usize points i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pick1 i
    let i5 ← Slice.index_usize kept i4
    let i6 ← mldsa.ring.mul i5 t
    let gap ← mldsa.ring.sub i3 i6
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i7 ← mldsa.ring.mul t scale
    let i8 ← mldsa.ring.mul gap i7
    let v1 ← alloc.vec.Vec.push v i8
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [seed_engine::roots::thirds]: loop 1:
    Source: 'seed-engine/src/roots.rs' -/
@[rust_loop]
def _root_.seed_engine.roots.thirds_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (kept : Slice Std.U32) (pick1 : alloc.vec.Vec Std.Usize)
  (inverse : alloc.vec.Vec Std.U32)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (scale : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => roots.thirds_loop1.body points kept pick1 inverse
      scale iter1 out1)
    (iter, out)

/-- [seed_engine::roots::thirds]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.thirds
  (points : Slice Std.U32) (kept : Slice Std.U32) (cubes : Slice Std.U32)
  (count : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) Abort)
  := do
  let i := Slice.len points
  let i1 := Slice.len cubes
  massert (i = i1)
  let i2 := Slice.len kept
  let i3 := Slice.len cubes
  massert (i2 = i3)
  let i4 := Slice.len points
  massert (count <= i4)
  let i5 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let r ←
    roots.picks core.marker.CopyU32 (core.convert.IntoFrom
      core.convert.FromU64U32) cubes count i5
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i6 ← mldsa.ring.Q - 1#u32
    let i7 ← i6 - 1862315#u32
    let inverse ← roots.powers cubes i7
    let i8 := Slice.len cubes
    let wrong ←
      roots.thirds_loop0 { start := 0#usize, «end» := i8 } cubes inverse false
    if wrong
    then ok (core.result.Result.Err Abort.Test)
    else
      let v := alloc.vec.Vec.with_capacity Std.U32 count
      let out ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let scale ← fq.inverse 1898495#u32
      let out1 ←
        roots.thirds_loop1 { start := 0#usize, «end» := count } points kept val
          inverse out scale
      ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (core.convert.FromSame Abort)
      residual

/-- [seed_engine::roots::trits]:
    Source: 'seed-engine/src/roots.rs' -/
def _root_.seed_engine.roots.trits
  (points : Slice Std.U32) (kept : Slice Std.U32) (cubes : Slice Std.U32)
  (count : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) Abort)
  := do
  roots.thirds points kept cubes count

end seed_engine
