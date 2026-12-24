-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Digits
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
import Rust.Std.Extra.PowerOfTwo
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::halves::width]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.width (row : params.Row) : Result Std.Usize := do
  let i ← params.Row.modulus row
  let i1 ← core.num.U32.trailing_zeros i
  ok (UScalar.cast .Usize i1)

/-- [ogive::halves::even]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.even (row : params.Row) : Result Bool := do
  let i ← params.Row.modulus row
  core.num.U32.is_power_of_two i

/-- [ogive::halves::half_len]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.half_len (row : params.Row) : Result Std.Usize := do
  let b ← halves.even row
  if b
  then
    let i ← halves.width row
    let i1 ← params.HALF_W
    let i2 ← i1 * i
    i2 / 8#usize
  else digits.len row.grid

/-- [ogive::halves::even_pad]: loop body 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop_body]
def _root_.ogive.halves.even_pad_loop.body
  (row : params.Row) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let s := alloc.vec.Vec.deref v
    let i ← halves.width row
    let i1 ← i * p
    let i2 ← halves.width row
    let i3 ← pack.bits_at s i1 i2
    let i4 ← lift (UScalar.cast .U16 i3)
    let s1 ← Slice.update out p i4
    ok (cont (iter1, s1))

/-- [ogive::halves::even_pad]: loop 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop]
def _root_.ogive.halves.even_pad_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (out : Slice Std.U16) (v : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, out1) => halves.even_pad_loop.body row v iter1 out1)
    (iter, out)

/-- [ogive::halves::even_pad]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.even_pad
  (row : params.Row) (stream : mldsa.keccak.Stream) (out : Slice Std.U16) :
  Result (mldsa.keccak.Stream × (Slice Std.U16))
  := do
  let i ← halves.half_len row
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let bytes ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let i1 ← params.HALF_W
  let v1 := deref_mut_back s1
  let out1 ← halves.even_pad_loop { start := 0#usize, «end» := i1 } row out v1
  ok (stream1, out1)

/-- [ogive::halves::pads]: loop body 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop_body]
def _root_.ogive.halves.pads_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (stream : mldsa.keccak.Stream) (out : wipe.Wiped (alloc.vec.Vec Std.U16))
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (wipe.Wiped (alloc.vec.Vec Std.U16)) × Bool) (mldsa.keccak.Stream ×
    (wipe.Wiped (alloc.vec.Vec Std.U16)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, out, fine))
  | some j =>
    let i ← params.HALF_W
    let i1 ← i * j
    let i2 ← j + 1#usize
    let i3 ← params.HALF_W
    let i4 ← i3 * i2
    let (half, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) out { start := i1, «end» := i4 }
    let b ← halves.even row
    if b
    then
      let (stream1, half1) ← halves.even_pad row stream half
      let v := index_mut_back half1
      ok (cont (iter1, stream1, v, fine))
    else
      let (b1, stream1, half1) ← digits.pad row.grid stream half
      let v := index_mut_back half1
      ok (cont (iter1, stream1, v, fine && b1))

/-- [ogive::halves::pads]: loop 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop]
def _root_.ogive.halves.pads_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (stream : mldsa.keccak.Stream) (out : wipe.Wiped (alloc.vec.Vec Std.U16))
  (fine : Bool) :
  Result (mldsa.keccak.Stream × (wipe.Wiped (alloc.vec.Vec Std.U16)) × Bool)
  := do
  loop
    (fun (iter1, stream1, out1, fine1) => halves.pads_loop.body row iter1
      stream1 out1 fine1)
    (iter, stream, out, fine)

/-- [ogive::halves::pads]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.pads
  (row : params.Row) (stream : mldsa.keccak.Stream) (count : Std.Usize) :
  Result ((Option (wipe.Wiped (alloc.vec.Vec Std.U16))) × mldsa.keccak.Stream)
  := do
  let i ← params.HALF_W
  let i1 ← i * count
  let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i1
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes)) v
  let (stream1, out1, fine) ←
    halves.pads_loop { start := 0#usize, «end» := count } row stream out true
  if fine
  then ok (some out1, stream1)
  else ok (none, stream1)

/-- [ogive::halves::take_half]: loop body 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop_body]
def _root_.ogive.halves.take_half_loop.body
  (row : params.Row) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← halves.width row
    let i1 ← i * p
    let i2 ← halves.width row
    let i3 ← pack.bits_at b i1 i2
    let i4 ← lift (UScalar.cast .U16 i3)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [ogive::halves::take_half]: loop 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop]
def _root_.ogive.halves.take_half_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => halves.take_half_loop.body row b iter1 out1)
    (iter, out)

/-- [ogive::halves::take_half]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.take_half
  (row : params.Row) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let b1 ← halves.even row
  if b1
  then
    let i := Slice.len b
    let i1 ← halves.half_len row
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← params.HALF_W
      let out := alloc.vec.Vec.with_capacity Std.U16 i2
      let i3 ← params.HALF_W
      let out1 ←
        halves.take_half_loop { start := 0#usize, «end» := i3 } row b out
      ok (core.result.Result.Ok out1)
  else digits.take row.grid b

/-- [ogive::halves::open]: loop body 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop_body]
def _root_.ogive.halves.open_loop.body
  (i : Std.U32) (x : Slice Std.U16) (step : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some p =>
    let i1 ← Slice.index_usize x p
    let v ← lift (core.convert.num.FromU64U16.from i1)
    let i2 ←
      if i = 0#u32
      then
        do
        let i3 ← 2#u64 * v
        let i4 ← i3 + 2#u64
        let i5 ← lift (core.convert.num.FromU64U32.from mldsa.ring.Q)
        let i6 ← i4 * i5
        let i7 ← i6 >>> 11#i32
        let i8 ← lift (core.convert.num.FromU64U32.from mldsa.ring.Q)
        let i9 ← i7 % i8
        ok (UScalar.cast .U32 i9)
      else do
           let i3 ← lift (UScalar.cast .U32 v)
           i3 * step
    let i3 ← p / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w i3
    let i4 ← p % 256#usize
    let a1 ← Array.update a i4 i2
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [ogive::halves::open]: loop 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop]
def _root_.ogive.halves.open_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (x : Slice Std.U16)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) (step : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => halves.open_loop.body i x step iter1 w1)
    (iter, w)

/-- [ogive::halves::open]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.open
  (row : params.Row) (x : Slice Std.U16) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let w ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.K2
  let i ← core.cmp.Ord.max.trait_default core.cmp.OrdU32 row.grid 1#u32
  let step ← params.CELL / i
  let i1 ← params.HALF_W
  let i2 ← 2#usize * i1
  halves.open_loop { start := 0#usize, «end» := i2 } row.grid x w step

/-- [ogive::halves::sources]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.sources
  (form : params.Form) : Result (Array (Array Std.Usize 2#usize) 2#usize) := do
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Three
  if b
  then
    ok
      (Array.make 2#usize [
        Array.make 2#usize [ 0#usize, 2#usize ],
        Array.make 2#usize [ 1#usize, 2#usize ]
        ])
  else
    ok
      (Array.make 2#usize [
        Array.make 2#usize [ 0#usize, 2#usize ],
        Array.make 2#usize [ 1#usize, 3#usize ]
        ])

/-- [ogive::halves::fold]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.fold (x : Std.U32) (m : Std.U32) : Result Std.U32 := do
  let less ← lift (core.num.U32.wrapping_sub x m)
  let i ← less >>> 31#i32
  let i1 ← lift (core.num.U32.wrapping_sub 0#u32 i)
  let i2 ← lift (m &&& i1)
  ok (core.num.U32.wrapping_add less i2)

/-- [ogive::halves::sub]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.sub (a : Std.U32) (b : Std.U32) (m : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_add a m)
  let i1 ← lift (core.num.U32.wrapping_sub i b)
  halves.fold i1 m

/-- [ogive::halves::add]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.add (a : Std.U32) (b : Std.U32) (m : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_add a b)
  halves.fold i m

/-- [ogive::halves::value]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.value
  (w : Slice (Array Std.U32 256#usize)) (p : Std.Usize) : Result Std.U32 := do
  let i ← p / 256#usize
  let i1 ← p % 256#usize
  let a ← Slice.index_usize w i
  Array.index_usize a i1

/-- [ogive::halves::bracket]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.bracket (row : params.Row) (x : Std.U32) : Result Std.U32 := do
  if row.grid = 0#u32
  then
    let i ← x >>> 10#i32
    let i1 ← lift (core.num.U32.wrapping_add x i)
    i1 >>> 13#i32
  else ok x

/-- [ogive::halves::both]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.both
  (row : params.Row) (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  if row.grid = 0#u32
  then let i ← mldsa.ring.add a b
       halves.bracket row i
  else let i ← params.Row.modulus row
       halves.add a b i

/-- [ogive::halves::code]: loop body 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop_body]
def _root_.ogive.halves.code_loop.body
  (row : params.Row) (form : params.Form) («at» : Std.Usize)
  (led : Slice (Array Std.U32 256#usize))
  (held : Slice (Array Std.U32 256#usize)) (m : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← params.HALF_W
    let q ← p + i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        params.Form.Insts.CoreCmpPartialEqForm form params.Form.Three
    let (iter2, x) ←
      if b
      then
        do
        let i1 ← «at» % 2#usize
        let i2 ← params.HALF_W
        let i3 ← i2 * i1
        let i4 ← p + i3
        let i5 ← halves.value led i4
        let x1 ← halves.bracket row i5
        ok (iter1, x1)
      else
        if «at» = 0#usize
        then
          do
          let i1 ← halves.value led p
          let i2 ← halves.value held p
          let i3 ← halves.both row i1 i2
          let i4 ← halves.value held q
          let i5 ← halves.bracket row i4
          let x1 ← halves.sub i3 i5 m
          ok (iter1, x1)
        else
          do
          let i1 ←
            if «at» = 1#usize
            then
              do
              let i2 ← halves.value held q
              let i3 ← halves.value led q
              let i4 ← halves.both row i2 i3
              let i5 ← halves.value led p
              let i6 ← halves.bracket row i5
              halves.sub i4 i6 m
            else
              do
              let i2 ← halves.value held p
              let i3 ← halves.bracket row i2
              let i4 ← halves.value led q
              let i5 ← halves.bracket row i4
              halves.add i3 i5 m
          ok (iter1, i1)
    let i1 ← lift (UScalar.cast .U16 x)
    let s ← Slice.update out p i1
    ok (cont (iter2, s))

/-- [ogive::halves::code]: loop 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop]
def _root_.ogive.halves.code_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (form : params.Form) («at» : Std.Usize)
  (led : Slice (Array Std.U32 256#usize))
  (held : Slice (Array Std.U32 256#usize)) (out : Slice Std.U16) (m : Std.U32)
  :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, out1) => halves.code_loop.body row form «at» led held m iter1
      out1)
    (iter, out)

/-- [ogive::halves::code]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.code
  (row : params.Row) (form : params.Form) («at» : Std.Usize)
  (led : Slice (Array Std.U32 256#usize))
  (held : Slice (Array Std.U32 256#usize)) (out : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  let m ← params.Row.modulus row
  let i ← params.HALF_W
  halves.code_loop { start := 0#usize, «end» := i } row form «at» led held out
    m

/-- [ogive::halves::put_half]: loop body 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop_body]
def _root_.ogive.halves.put_half_loop.body
  (row : params.Row) (v : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (bits : pack.Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Bits) pack.Bits)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some p =>
    let i ← Slice.index_usize v p
    let i1 ← lift (core.convert.num.FromU64U16.from i)
    let i2 ← halves.width row
    let bits1 ← pack.Bits.put bits i1 i2
    ok (cont (iter1, bits1))

/-- [ogive::halves::put_half]: loop 0:
    Source: 'ogive/src/halves.rs' -/
@[rust_loop]
def _root_.ogive.halves.put_half_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (v : Slice Std.U16) (bits : pack.Bits) :
  Result pack.Bits
  := do
  loop
    (fun (iter1, bits1) => halves.put_half_loop.body row v iter1 bits1)
    (iter, bits)

/-- [ogive::halves::put_half]:
    Source: 'ogive/src/halves.rs' -/
def _root_.ogive.halves.put_half
  (row : params.Row) (v : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  ct.open_slice core.marker.CopyU16 v
  let b ← halves.even row
  if b
  then
    let i ← halves.width row
    let i1 ← params.HALF_W
    let i2 ← i1 * i
    let bits ← pack.Bits.new i2
    let i3 ← params.HALF_W
    let bits1 ←
      halves.put_half_loop { start := 0#usize, «end» := i3 } row v bits
    let v1 := bits1.bytes
    let s := alloc.vec.Vec.deref v1
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  else digits.put row.grid v out

end ogive
