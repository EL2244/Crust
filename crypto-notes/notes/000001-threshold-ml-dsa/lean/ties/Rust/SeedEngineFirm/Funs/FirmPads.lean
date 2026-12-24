-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::pads::values]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.values_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.U32) ((Slice Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over»))
  | some i =>
    let i1 ← i / 3#usize
    let i2 ← 4#usize * i1
    let i3 ← i / 3#usize
    let i4 ← 4#usize * i3
    let i5 ← i4 + 4#usize
    let b ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i2, «end» := i5 }
    let i6 ← Slice.index_usize b 0#usize
    let i7 ← Slice.index_usize b 1#usize
    let i8 ← Slice.index_usize b 2#usize
    let i9 ← Slice.index_usize b 3#usize
    let i10 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i6, i7, i8, i9 ]))
    let i11 ← i % 3#usize
    let i12 ← 10#usize * i11
    let i13 ← i10 >>> i12
    let i14 ← lift (i13 &&& 1023#u32)
    let out1 ← Slice.update out i i14
    let i15 ← fp.MOD - 1#u32
    let i16 ← Slice.index_usize out1 i
    let i17 ← lift (core.num.U32.wrapping_sub i15 i16)
    let over1 ← lift («over» ||| i17)
    ok (cont (iter1, out1, over1))

/-- [seed_engine::firm::pads::values]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.values_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : Slice Std.U32) («over» : Std.U32) :
  Result ((Slice Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, out1, over1) => firm.pads.values_loop0.body bytes iter1 out1
      over1)
    (iter, out, «over»)

/-- [seed_engine::firm::pads::values]: loop body 1:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.values_loop1.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.U32) ((Slice Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over»))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i3 ||| i8)
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Slice.index_usize bytes i11
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← lift (i13 &&& 127#u32)
    let i15 ← i14 <<< 16#i32
    let i16 ← lift (i9 ||| i15)
    let out1 ← Slice.update out i i16
    let i17 ← mldsa.ring.Q - 1#u32
    let i18 ← Slice.index_usize out1 i
    let i19 ← lift (core.num.U32.wrapping_sub i17 i18)
    let over1 ← lift («over» ||| i19)
    ok (cont (iter1, out1, over1))

/-- [seed_engine::firm::pads::values]: loop 1:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.values_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : Slice Std.U32) («over» : Std.U32) :
  Result ((Slice Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, out1, over1) => firm.pads.values_loop1.body bytes iter1 out1
      over1)
    (iter, out, «over»)

/-- [seed_engine::firm::pads::values]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.values
  (bytes : Slice Std.U8) (short : Bool) (out : Slice Std.U32) :
  Result (Bool × (Slice Std.U32))
  := do
  let i ← if short
          then ok (Slice.len out)
          else ok 0#usize
  let (out1, «over») ←
    firm.pads.values_loop0 { start := 0#usize, «end» := i } bytes out 0#u32
  let i1 ← if short
           then ok 0#usize
           else ok (Slice.len out1)
  let (out2, over1) ←
    firm.pads.values_loop1 { start := 0#usize, «end» := i1 } bytes out1 «over»
  let i2 ← over1 >>> 31#i32
  let i3 ← ct.open core.marker.CopyU32 i2
  ok (decide (i3 = 1#u32), out2)

/-- [seed_engine::firm::pads::PAD]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.pads.PAD : Str := Rust.toStr "seed-engine/firm-pad"

/-- [seed_engine::firm::pads::spare]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.spare
  (block : Array Std.U8 136#usize) (key : Array Std.U8 32#usize)
  (set : Std.U32) («at» : Std.Usize) (short : Bool) :
  Result Std.U32
  := do
  let bytes := Array.repeat 128#usize 0#u8
  let i ← lift (UScalar.cast .U64 «at»)
  let i1 ← i + 1#u64
  let number ← lift (core.num.U64.to_le_bytes i1)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := 64#usize }
  let a ← lift (core.num.U32.to_le_bytes set)
  let s1 ← lift (Array.to_slice a)
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block
      { start := 68#usize, «end» := 69#usize }
  let s3 ← lift (Array.to_slice number)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let s5 ← hash.prf key firm.pads.PAD s4
  let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
  let bytes1 := to_slice_mut_back s7
  let s8 ← lift (Array.to_slice bytes1)
  let o ← long.first_good s8 short
  let out ← lift (core.option.Option.unwrap_or o 0#u32)
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok out

/-- [seed_engine::firm::pads::good]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.good_loop.body
  (block : Array Std.U8 136#usize) (key : Array Std.U8 32#usize)
  (set : Std.U32) (short : Bool) («end» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let b ← ct.open core.core.marker.CopyBool (i1 >= «end»)
    if b
    then
      let i2 ← firm.pads.spare block key set i short
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out i
      let out1 := index_mut_back i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::pads::good]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.good_loop
  (iter : core.ops.range.Range Std.Usize) (block : Array Std.U8 136#usize)
  (key : Array Std.U8 32#usize) (set : Std.U32) (short : Bool)
  (out : alloc.vec.Vec Std.U32) («end» : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.pads.good_loop.body block key set short «end»
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::pads::good]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.good
  (block : Array Std.U8 136#usize) (key : Array Std.U8 32#usize)
  (set : Std.U32) (bytes : Slice Std.U8) (count : Std.Usize) (short : Bool) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  let «end» ← if short
              then ok fp.MOD
              else ok mldsa.ring.Q
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (any, s1) ← firm.pads.values bytes short s
  let (out1, i) ←
    if any
    then let out2 := deref_mut_back s1
         ok (out2, count)
    else let out2 := deref_mut_back s1
         ok (out2, 0#usize)
  firm.pads.good_loop { start := 0#usize, «end» := i } block key set short out1
    «end»

/-- [seed_engine::firm::pads::all_good]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.all_good_loop.body
  (block : Array Std.U8 136#usize) (keys1 : Slice (Array Std.U8 32#usize))
  (sets : Slice Std.U32) (bytes : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (short : Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize keys1 l
    let i ← Slice.index_usize sets l
    let v ← Slice.index_usize bytes l
    let s := alloc.vec.Vec.deref v
    let v1 ← firm.pads.good block a i s count short
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::pads::all_good]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.all_good_loop
  (iter : core.ops.range.Range Std.Usize) (block : Array Std.U8 136#usize)
  (keys1 : Slice (Array Std.U8 32#usize)) (sets : Slice Std.U32)
  (bytes : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (short : Bool)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => firm.pads.all_good_loop.body block keys1 sets bytes
      count short iter1 out1)
    (iter, out)

/-- [seed_engine::firm::pads::all_good]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.all_good
  (block : Array Std.U8 136#usize) (keys1 : Slice (Array Std.U8 32#usize))
  (sets : Slice Std.U32) (bytes : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (short : Bool) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len keys1
  firm.pads.all_good_loop { start := 0#usize, «end» := i } block keys1 sets
    bytes count short (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [seed_engine::firm::pads::halves]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.halves_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i9 ← lift (i3 ||| i8)
    let out1 := index_mut_back i9
    ok (cont (iter1, out1))

/-- [seed_engine::firm::pads::halves]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.halves_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => firm.pads.halves_loop.body bytes iter1 out1)
    (iter, out)

/-- [seed_engine::firm::pads::halves]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.halves
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  firm.pads.halves_loop { start := 0#usize, «end» := count } bytes out

/-- [seed_engine::firm::pads::all_halves]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.all_halves_loop.body
  (bytes : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize bytes l
    let s := alloc.vec.Vec.deref v
    let v1 ← firm.pads.halves s count
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [seed_engine::firm::pads::all_halves]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.all_halves_loop
  (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => firm.pads.all_halves_loop.body bytes count iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::pads::all_halves]:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.all_halves
  (bytes : Slice (alloc.vec.Vec Std.U8)) (keys1 : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  firm.pads.all_halves_loop { start := 0#usize, «end» := keys1 } bytes count
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [seed_engine::firm::pads::shorten]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.shorten
  (bytes : alloc.vec.Vec Std.U8) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) bytes { start := len }
  let s1 ← Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s
  let bytes1 := index_mut_back s1
  alloc.vec.Vec.truncate Global bytes1 len

/-- [seed_engine::firm::pads::shorten_all]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.shorten_all_loop.body
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some l =>
    let (v, index_mut_back) ← Slice.index_mut_usize bytes l
    let v1 ← firm.pads.shorten v len
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [seed_engine::firm::pads::shorten_all]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.shorten_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bytes1) => firm.pads.shorten_all_loop.body len iter1 bytes1)
    (iter, bytes)

/-- [seed_engine::firm::pads::shorten_all]:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.shorten_all
  (bytes : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (len : Std.Usize)
  :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  firm.pads.shorten_all_loop { start := 0#usize, «end» := count } bytes len

/-- [seed_engine::firm::pads::lay]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.lay_loop.body
  (states : lanes.States) (lane : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) into
        { start := i, «end» := i2 }
    let a ← Array.index_usize states.words w
    let i3 ← Array.index_usize a lane
    let a1 ← lift (core.num.U64.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let into1 := index_mut_back s2
    ok (cont (iter1, into1))

/-- [seed_engine::firm::pads::lay]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.lay_loop
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (lane : Std.Usize) (into : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, into1) => firm.pads.lay_loop.body states lane iter1 into1)
    (iter, into)

/-- [seed_engine::firm::pads::lay]:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.lay
  (states : lanes.States) (lane : Std.Usize) (into : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  firm.pads.lay_loop { start := 0#usize, «end» := lanes.WORDS } states lane
    into

/-- [seed_engine::firm::pads::lay_all]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.lay_all_loop.body
  (states : lanes.States) («from» : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some l =>
    let i ← l - «from»
    let (v, index_mut_back) ← Slice.index_mut_usize bytes l
    let i1 ← 8#usize * lanes.WORDS
    let i2 ← i1 * b
    let i3 ← 8#usize * lanes.WORDS
    let i4 ← b + 1#usize
    let i5 ← i3 * i4
    let (s, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := i2, «end» := i5 }
    let s1 ← firm.pads.lay states i s
    let v1 := index_mut_back1 s1
    let s2 := index_mut_back v1
    ok (cont (iter1, s2))

/-- [seed_engine::firm::pads::lay_all]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.lay_all_loop
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (bytes : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) (b : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bytes1) => firm.pads.lay_all_loop.body states «from» b iter1
      bytes1)
    (iter, bytes)

/-- [seed_engine::firm::pads::lay_all]:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.lay_all
  (states : lanes.States) (bytes : Slice (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) («to» : Std.Usize) (b : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  firm.pads.lay_all_loop { start := «from», «end» := «to» } states bytes «from»
    b

/-- [seed_engine::firm::pads::squeezed]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.squeezed_loop0.body
  (blocks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some _ =>
    let i ← 8#usize * lanes.WORDS
    let i1 ← i * blocks
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
    let bytes1 ← alloc.vec.Vec.push bytes v
    ok (cont (iter1, bytes1))

/-- [seed_engine::firm::pads::squeezed]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.squeezed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (blocks : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bytes1) => firm.pads.squeezed_loop0.body blocks iter1 bytes1)
    (iter, bytes)

/-- [seed_engine::firm::pads::squeezed]: loop body 1:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.squeezed_loop1.body
  («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (lanes.States × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, bytes))
  | some b =>
    let states1 ← lanes.States.permute states
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
    let s1 ← firm.pads.lay_all states1 s «from» «to» b
    let bytes1 := deref_mut_back s1
    ok (cont (iter1, states1, bytes1))

/-- [seed_engine::firm::pads::squeezed]: loop 1:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.squeezed_loop1
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (lanes.States × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, states1, bytes1) => firm.pads.squeezed_loop1.body «from» «to»
      iter1 states1 bytes1)
    (iter, states, bytes)

/-- [seed_engine::firm::pads::squeezed]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.squeezed
  (states : lanes.States) (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  («from» : Std.Usize) («to» : Std.Usize) (blocks : Std.Usize) :
  Result (lanes.States × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let bytes1 ←
    firm.pads.squeezed_loop0 { start := «from», «end» := «to» } bytes blocks
  firm.pads.squeezed_loop1 { start := 0#usize, «end» := blocks } states bytes1
    «from» «to»

/-- [seed_engine::firm::pads::named]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.named_loop.body
  (sets : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, block))
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block
        { start := 64#usize, «end» := 68#usize }
    let i ← Slice.index_usize sets l
    let a ← lift (core.num.U32.to_le_bytes i)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i1 ← l - «from»
    let block1 := index_mut_back s2
    let states1 ← lanes.States.absorb states i1 block1
    ok (cont (iter1, states1, block1))

/-- [seed_engine::firm::pads::named]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.named_loop
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize) (sets : Slice Std.U32) («from» : Std.Usize)
  :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, states1, block1) => firm.pads.named_loop.body sets «from»
      iter1 states1 block1)
    (iter, states, block)

/-- [seed_engine::firm::pads::named]:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.named
  (states : lanes.States) (block : Array Std.U8 136#usize)
  (sets : Slice Std.U32) («from» : Std.Usize) («to» : Std.Usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  firm.pads.named_loop { start := «from», «end» := «to» } states block sets
    «from»

/-- [seed_engine::firm::pads::keyed]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.keyed_loop.body
  (keys1 : Slice (Array Std.U8 32#usize)) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (key : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, key))
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) key
        { start := 5#usize, «end» := 37#usize }
    let a ← Slice.index_usize keys1 l
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i ← l - «from»
    let key1 := index_mut_back s2
    let states1 ← lanes.States.absorb states i key1
    ok (cont (iter1, states1, key1))

/-- [seed_engine::firm::pads::keyed]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.keyed_loop
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (key : Array Std.U8 136#usize) (keys1 : Slice (Array Std.U8 32#usize))
  («from» : Std.Usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, states1, key1) => firm.pads.keyed_loop.body keys1 «from» iter1
      states1 key1)
    (iter, states, key)

/-- [seed_engine::firm::pads::keyed]:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.keyed
  (states : lanes.States) (key : Array Std.U8 136#usize)
  (keys1 : Slice (Array Std.U8 32#usize)) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  firm.pads.keyed_loop { start := «from», «end» := «to» } states key keys1
    «from»

/-- [seed_engine::firm::pads::{seed_engine::firm::pads::Pass}::group]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.Pass.group
  (self : firm.pads.Pass) (keys1 : Slice (Array Std.U8 32#usize))
  (sets : Slice Std.U32) (first : Std.Usize) (blocks : Std.Usize)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (firm.pads.Pass × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let «from» ← lanes.LANES * first
  let i := Slice.len keys1
  let i1 ← first + 1#usize
  let i2 ← lanes.LANES * i1
  let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
  let s ← lanes.States.start self.states self.start
  let (s1, a) ← firm.pads.keyed s self.key keys1 «from» «to»
  let s2 ← lanes.States.permute s1
  let (s3, a1) ← firm.pads.named s2 self.block sets «from» «to»
  let (s4, bytes1) ← firm.pads.squeezed s3 bytes «from» «to» blocks
  ok ({ self with states := s4, key := a, block := a1 }, bytes1)

/-- [seed_engine::firm::pads::{seed_engine::firm::pads::Pass}::all]: loop body 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.pads.Pass.all_loop.body
  (keys1 : Slice (Array Std.U8 32#usize)) (sets : Slice Std.U32)
  (blocks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.pads.Pass) (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.pads.Pass ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (firm.pads.Pass × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, bytes))
  | some first =>
    let (self1, bytes1) ←
      firm.pads.Pass.group self keys1 sets first blocks bytes
    ok (cont (iter1, self1, bytes1))

/-- [seed_engine::firm::pads::{seed_engine::firm::pads::Pass}::all]: loop 0:
    Source: 'seed-engine/src/firm/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.pads.Pass.all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.pads.Pass)
  (keys1 : Slice (Array Std.U8 32#usize)) (sets : Slice Std.U32)
  (blocks : Std.Usize) (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (firm.pads.Pass × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, self1, bytes1) => firm.pads.Pass.all_loop.body keys1 sets
      blocks iter1 self1 bytes1)
    (iter, self, bytes)

/-- [seed_engine::firm::pads::{seed_engine::firm::pads::Pass}::all]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.Pass.all
  (self : firm.pads.Pass) (keys1 : Slice (Array Std.U8 32#usize))
  (sets : Slice Std.U32) (blocks : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × firm.pads.Pass)
  := do
  let i := Slice.len keys1
  let bytes := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.key
      { «end» := 5#usize }
  let s1 ← lift (Array.to_slice lanes.KEY_HEAD)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i1 := Slice.len keys1
  let i2 ← core.num.Usize.div_ceil i1 lanes.LANES
  let a := index_mut_back s2
  let (self1, bytes1) ←
    firm.pads.Pass.all_loop { start := 0#usize, «end» := i2 }
      { self with key := a } keys1 sets blocks bytes
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self1.key
  ok (bytes1, { self1 with key := a1 })

/-- [seed_engine::firm::pads::input]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.input
  (label : firm.pads.Label) : Result (Array Std.U8 136#usize) := do
  let out := Array.repeat 136#usize 0#u8
  let i ← lift (UScalar.cast .U16 label.round)
  let round ← lift (core.num.U16.to_le_bytes i)
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 64#usize }
  let s1 ← lift (Array.to_slice label.setup)
  let s2 ← lift (Array.to_slice round)
  let s3 ← lift (Array.to_slice label.view)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let a ← hash.digest (Rust.toStr "seed-engine/firm-pad-name") s4
  let s5 ← lift (Array.to_slice a)
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s5
  let i1 := read_discriminant label.class
  let out1 := index_mut_back s6
  let i2 ← lift (IScalar.hcast .U8 i1)
  let out2 ← Array.update out1 68#usize i2
  let (s7, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out2
      { start := 77#usize, «end» := 80#usize }
  let s8 ← lift (Array.to_slice (Array.make 3#usize [ 0#u8, 1#u8, 4#u8 ]))
  let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
  let i3 ← 8#usize * lanes.WORDS
  let i4 ← i3 - 1#usize
  let out3 := index_mut_back1 s9
  Array.update out3 i4 128#u8

/-- [seed_engine::firm::pads::streams]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.streams
  (label : firm.pads.Label) (keys1 : Slice (Array Std.U8 32#usize))
  (sets : Slice Std.U32) (count : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)))
  := do
  let start ← lanes.prefix (Rust.toStr "KMAC") firm.pads.PAD
  let states ← lanes.States.new
  let block ← firm.pads.input label
  let a := Array.repeat 136#usize 0#u8
  let short ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq label.class
      firm.pads.Class.Short
  let i ← 3#usize * count
  let i1 ← core.num.Usize.div_ceil count 3#usize
  let i2 ← 4#usize * i1
  let i3 ← 2#usize * count
  let i4 := read_discriminant label.class
  let i5 ← lift (IScalar.hcast .Usize i4)
  let len ←
    Array.index_usize (Array.make 5#usize [ count, i, i2, i3, 0#usize ]) i5
  let i6 ← 8#usize * lanes.WORDS
  let i7 ← core.num.Usize.div_ceil len i6
  let (bytes, pass) ←
    firm.pads.Pass.all { start, states, key := a, block } keys1 sets i7
  let b ←
    firm.pads.Class.Insts.CoreCmpPartialEqClass.eq label.class
      firm.pads.Class.Bits
  if b
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
    let i8 := Slice.len keys1
    let s1 ← firm.pads.shorten_all s i8 len
    let bytes1 := deref_mut_back s1
    ok (bytes1, alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  else
    let b1 ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq label.class
        firm.pads.Class.Wide
    let residues ←
      if b1
      then
        let s := alloc.vec.Vec.deref bytes
        let i8 := Slice.len keys1
        firm.pads.all_halves s i8 count
      else
        let s := alloc.vec.Vec.deref bytes
        firm.pads.all_good pass.block keys1 sets s count short
    let bytes1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    ok (bytes1, residues)

/-- [seed_engine::firm::pads::value]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.value
  (units : Slice Std.U32) (n : Std.Usize) (i : Std.Usize) (gap : Std.Usize) :
  Result Std.U64
  := do
  let (low, high) ←
    if gap = 0#usize
    then
      do
      let i1 ← 2#usize * i
      let i2 ← 2#usize * i
      let i3 ← i2 + 1#usize
      ok (i1, i3)
    else do
         let i1 ← i + gap
         ok (i, i1)
  if n > 16#usize
  then
    let i1 ← Slice.index_usize units low
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Slice.index_usize units high
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i4 <<< 16#i32
    ok (i2 ||| i5)
  else let i1 ← Slice.index_usize units i
       ok (UScalar.cast .U64 i1)

/-- [seed_engine::firm::pads::{impl core::clone::Clone for seed_engine::firm::pads::Class}::clone]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.Class.Insts.CoreCloneClone.clone
  (self : firm.pads.Class) : Result firm.pads.Class := do
  ok self

/-- Trait implementation: [seed_engine::firm::pads::{impl core::clone::Clone for seed_engine::firm::pads::Class}]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.Class.Insts.CoreCloneClone : core.clone.Clone firm.pads.Class
  := {
  clone := firm.pads.Class.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::pads::{impl core::marker::Copy for seed_engine::firm::pads::Class}]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.Class.Insts.CoreMarkerCopy : core.marker.Copy firm.pads.Class
  := {
  cloneInst := firm.pads.Class.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::firm::pads::{impl core::marker::StructuralPartialEq for seed_engine::firm::pads::Class}]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.Class.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.pads.Class := {
}

/-- Trait implementation: [seed_engine::firm::pads::{impl core::cmp::PartialEq<seed_engine::firm::pads::Class> for seed_engine::firm::pads::Class}]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
impl_def firm.pads.Class.Insts.CoreCmpPartialEqClass : core.cmp.PartialEq
  firm.pads.Class firm.pads.Class := {
  eq := firm.pads.Class.Insts.CoreCmpPartialEqClass.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.pads.Class.Insts.CoreCmpPartialEqClass
}

/-- [seed_engine::firm::pads::{impl core::cmp::Eq for seed_engine::firm::pads::Class}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.Class.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.pads.Class) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::pads::{impl core::cmp::Eq for seed_engine::firm::pads::Class}]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.Class.Insts.CoreCmpEq : core.cmp.Eq firm.pads.Class := {
  partialEqInst := firm.pads.Class.Insts.CoreCmpPartialEqClass
  assert_fields_are_eq := firm.pads.Class.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::pads::{impl core::clone::Clone for seed_engine::firm::pads::Label}::clone]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.Label.Insts.CoreCloneClone.clone
  (self : firm.pads.Label) : Result firm.pads.Label := do
  ok self

/-- Trait implementation: [seed_engine::firm::pads::{impl core::clone::Clone for seed_engine::firm::pads::Label}]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.Label.Insts.CoreCloneClone : core.clone.Clone firm.pads.Label
  := {
  clone := firm.pads.Label.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::pads::{impl core::marker::Copy for seed_engine::firm::pads::Label}]
    Source: 'seed-engine/src/firm/pads.rs' -/
@[reducible]
def _root_.seed_engine.firm.pads.Label.Insts.CoreMarkerCopy : core.marker.Copy firm.pads.Label
  := {
  cloneInst := firm.pads.Label.Insts.CoreCloneClone
}

end seed_engine
