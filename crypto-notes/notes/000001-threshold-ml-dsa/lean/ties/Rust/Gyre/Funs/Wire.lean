-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::wire::digest_at]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.digest_at
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 64#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [gyre::wire::put_parties]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.put_parties_loop.body
  (parties : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize parties i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [gyre::wire::put_parties]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.put_parties_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (parties : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.put_parties_loop.body parties iter1 out1)
    (iter, out)

/-- [gyre::wire::put_parties]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.put_parties
  (out : alloc.vec.Vec Std.U8) (parties : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parties
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 := Slice.len parties
  wire.put_parties_loop { start := 0#usize, «end» := i2 } out1 parties

/-- [gyre::wire::place]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.place_loop.body
  (list : Slice Std.U32) (party : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let i1 ← Slice.index_usize list i
    if i1 = party
    then ok (cont (iter1, i))
    else ok (cont (iter1, found))

/-- [gyre::wire::place]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.place_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U32)
  (party : Std.U32) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => wire.place_loop.body list party iter1 found1)
    (iter, found)

/-- [gyre::wire::place]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.place
  (list : Slice Std.U32) (party : Std.U32) : Result Std.Usize := do
  let found := Slice.len list
  let i := Slice.len list
  wire.place_loop { start := 0#usize, «end» := i } list party found

/-- [gyre::wire::parties_at]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.parties_at_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize) (within : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (last : Std.U32) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32 × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1))
  | some i =>
    let i1 ← «at» + 1#usize
    let i2 ← i1 + i
    let i3 ← Slice.index_usize bytes i2
    let party ← lift (UScalar.cast .U32 i3)
    let (ok2, iter2) ←
      if party <= last
      then ok (false, iter1)
      else
        do
        let i4 ← wire.place within party
        let i5 := Slice.len within
        let b ← if i4 = i5
                then ok false
                else ok ok1
        ok (b, iter1)
    let out1 ← alloc.vec.Vec.push out party
    ok (cont (iter2, out1, party, ok2))

/-- [gyre::wire::parties_at]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.parties_at_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (within : Slice Std.U32) (out : alloc.vec.Vec Std.U32)
  (last : Std.U32) (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, out1, last1, ok2) => wire.parties_at_loop.body bytes «at»
      within iter1 out1 last1 ok2)
    (iter, out, last, ok1)

/-- [gyre::wire::parties_at]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.parties_at
  (bytes : Slice Std.U8) («at» : Std.Usize) (within : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len bytes
  if «at» >= i
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - «at»
    let i3 ← i2 - 1#usize
    let i4 ← Slice.index_usize bytes «at»
    let i5 ← lift (UScalar.cast .Usize i4)
    if i3 < i5
    then ok none
    else
      let i6 ← Slice.index_usize bytes «at»
      let i7 ← lift (UScalar.cast .Usize i6)
      let (out, ok1) ←
        wire.parties_at_loop { start := 0#usize, «end» := i7 } bytes «at»
          within (alloc.vec.Vec.new Std.U32) 0#u32 true
      if ok1
      then ok (some out)
      else ok none

/-- [gyre::wire::numbers]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.numbers_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← i1 + 1#u32
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [gyre::wire::numbers]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => wire.numbers_loop.body iter1 out1)
    (iter, out)

/-- [gyre::wire::numbers]:
    Source: 'gyre/src/wire.rs' -/
@[reducible]
def _root_.gyre.wire.numbers (n : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  wire.numbers_loop { start := 0#usize, «end» := n } (alloc.vec.Vec.new
    Std.U32)

/-- [gyre::wire::pack]: loop body 1:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.pack_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) (bits : Std.I32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32))
  := do
  if bits >= 8#i32
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let bits1 ← bits - 8#i32
    ok (cont (out1, held1, bits1))
  else ok (done (out, held, bits))

/-- [gyre::wire::pack]: loop 1:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.pack_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) (bits : Std.I32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32)
  := do
  loop
    (fun (out1, held1, bits1) => wire.pack_loop0_loop0.body out1 held1 bits1)
    (out, held, bits)

/-- [gyre::wire::pack]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.pack_loop0.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) (bits : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.I32) ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, bits))
  | some i =>
    let i1 ← Slice.index_usize v i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< bits
    let held1 ← held + i3
    let bits1 ← bits + 23#i32
    let (out1, held2, bits2) ← wire.pack_loop0_loop0 out held1 bits1
    ok (cont (iter1, out1, held2, bits2))

/-- [gyre::wire::pack]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (v : Slice Std.U32) (held : Std.U64) (bits : Std.I32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.I32)
  := do
  loop
    (fun (iter1, out1, held1, bits1) => wire.pack_loop0.body v iter1 out1 held1
      bits1)
    (iter, out, held, bits)

/-- [gyre::wire::pack]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.pack
  (out : alloc.vec.Vec Std.U8) (v : Slice Std.U32) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (out1, held, bits) ←
    wire.pack_loop0 { start := «from», «end» := «to» } out v 0#u64 0#i32
  if bits > 0#i32
  then let i ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out1 i
  else ok out1

/-- [gyre::wire::seed_at]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.seed_at
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 32#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [gyre::wire::packed_len]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.packed_len (n : Std.Usize) : Result Std.Usize := do
  let i ← 23#usize * n
  core.num.Usize.div_ceil i 8#usize

/-- [gyre::wire::packed]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.packed (v : Slice Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len v
  let i1 ← wire.packed_len i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len v
  wire.pack out v 0#usize i2

/-- [gyre::wire::unpack]: loop body 1:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.unpack_loop0_loop0.body
  (bytes : Slice Std.U8) (held : Std.U64) (bits : Std.I32) (next : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.I32 × Std.Usize) (Std.U64 × Std.I32 ×
    Std.Usize))
  := do
  if bits < 23#i32
  then
    let i ← Slice.index_usize bytes next
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< bits
    let held1 ← lift (core.num.U64.wrapping_add held i2)
    let next1 ← next + 1#usize
    let bits1 ← bits + 8#i32
    ok (cont (held1, bits1, next1))
  else ok (done (held, bits, next))

/-- [gyre::wire::unpack]: loop 1:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.unpack_loop0_loop0
  (bytes : Slice Std.U8) (held : Std.U64) (bits : Std.I32) (next : Std.Usize) :
  Result (Std.U64 × Std.I32 × Std.Usize)
  := do
  loop
    (fun (held1, bits1, next1) => wire.unpack_loop0_loop0.body bytes held1
      bits1 next1)
    (held, bits, next)

/-- [gyre::wire::unpack]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.unpack_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (held : Std.U64) (bits : Std.I32)
  (next : Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U64 × Std.I32 × Std.Usize × Bool) ((alloc.vec.Vec Std.U32) ×
    Std.U64 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, ok1))
  | some _ =>
    let (held1, bits1, next1) ← wire.unpack_loop0_loop0 bytes held bits next
    let i ← 1#u64 <<< 23#i32
    let i1 ← held1 % i
    let v ← lift (UScalar.cast .U32 i1)
    let b ← ct.open core.core.marker.CopyBool (v >= mldsa.ring.Q)
    let ok2 ← if b
              then ok false
              else ok ok1
    let out1 ← alloc.vec.Vec.push out v
    let held2 ← held1 >>> 23#i32
    let bits2 ← bits1 - 23#i32
    ok (cont (iter1, out1, held2, bits2, next1, ok2))

/-- [gyre::wire::unpack]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.unpack_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) (held : Std.U64) (bits : Std.I32)
  (next : Std.Usize) (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Std.U64 × Bool)
  := do
  loop
    (fun (iter1, out1, held1, bits1, next1, ok2) => wire.unpack_loop0.body
      bytes iter1 out1 held1 bits1 next1 ok2)
    (iter, out, held, bits, next, ok1)

/-- [gyre::wire::unpack]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.unpack
  (bytes : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len bytes
  if «at» > i
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - «at»
    let i3 ← wire.packed_len n
    if i2 < i3
    then ok none
    else
      let out := alloc.vec.Vec.with_capacity Std.U32 n
      let (out1, held, ok1) ←
        wire.unpack_loop0 { start := 0#usize, «end» := n } bytes out 0#u64
          0#i32 «at» true
      if ok1
      then
        let b ← ct.open core.core.marker.CopyBool (held = 0#u64)
        if b
        then ok (some out1)
        else
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) out1
          ok none
      else
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) out1
        ok none

/-- [gyre::wire::equal]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.equal_loop.body
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let gap1 ← lift (gap ||| i3)
    ok (cont (iter1, gap1))

/-- [gyre::wire::equal]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (b : Array Std.U8 32#usize) (gap : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, gap1) => wire.equal_loop.body a b iter1 gap1)
    (iter, gap)

/-- [gyre::wire::equal]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.equal
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) : Result Bool := do
  let gap ← wire.equal_loop { start := 0#usize, «end» := 32#usize } a b 0#u8
  ct.open core.core.marker.CopyBool (gap = 0#u8)

/-- [gyre::wire::same]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.same_loop.body
  (a : Array Std.U8 64#usize) (b : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let gap1 ← lift (gap ||| i3)
    ok (cont (iter1, gap1))

/-- [gyre::wire::same]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (b : Array Std.U8 64#usize) (gap : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, gap1) => wire.same_loop.body a b iter1 gap1)
    (iter, gap)

/-- [gyre::wire::same]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.same
  (a : Array Std.U8 64#usize) (b : Array Std.U8 64#usize) : Result Bool := do
  let gap ← wire.same_loop { start := 0#usize, «end» := 64#usize } a b 0#u8
  ct.open core.core.marker.CopyBool (gap = 0#u8)

/-- [gyre::wire::put_unsigned]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.put_unsigned_loop.body
  (bytes : Slice Std.U8) (keep : Std.Usize) (size : Std.Usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k * size
    let i1 ← «from» + i
    let i2 ← k * size
    let i3 ← «from» + i2
    let i4 ← i3 + keep
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i4 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [gyre::wire::put_unsigned]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.put_unsigned_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (bytes : Slice Std.U8) (keep : Std.Usize) (size : Std.Usize)
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.put_unsigned_loop.body bytes keep size «from»
      iter1 out1)
    (iter, out)

/-- [gyre::wire::put_unsigned]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.put_unsigned
  (out : alloc.vec.Vec Std.U8) (bytes : Slice Std.U8) («at» : Std.Usize)
  (keep : Std.Usize) (size : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec Std.U8))
  := do
  let i ← Slice.index_usize bytes «at»
  let count ← lift (UScalar.cast .Usize i)
  let i1 ← «at» + 1#usize
  let «from» ← i1 + count
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := «from» }
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let out2 ←
    wire.put_unsigned_loop { start := 0#usize, «end» := count } out1 bytes keep
      size «from»
  let i2 ← count * size
  let i3 ← «from» + i2
  ok (i3, out2)

/-- [gyre::wire::put_heads]: loop body 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre.wire.put_heads_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize) (keep : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k * size
    let i1 ← «at» + i
    let i2 ← k * size
    let i3 ← «at» + i2
    let i4 ← i3 + keep
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i4 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [gyre::wire::put_heads]: loop 0:
    Source: 'gyre/src/wire.rs' -/
@[rust_loop]
def _root_.gyre.wire.put_heads_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (bytes : Slice Std.U8) («at» : Std.Usize) (keep : Std.Usize)
  (size : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.put_heads_loop.body bytes «at» keep size iter1
      out1)
    (iter, out)

/-- [gyre::wire::put_heads]:
    Source: 'gyre/src/wire.rs' -/
def _root_.gyre.wire.put_heads
  (out : alloc.vec.Vec Std.U8) (bytes : Slice Std.U8) («at» : Std.Usize)
  (keep : Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len bytes
  let i1 ← i - «at»
  let i2 ← i1 / size
  wire.put_heads_loop { start := 0#usize, «end» := i2 } out bytes «at» keep
    size

end gyre
