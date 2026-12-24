-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.CoreSrcOption
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::view::{serac::view::Limits}::holds]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.Limits.holds
  (self : view.Limits) (rule1 : Std.U64) : Result Bool := do
  ok true

/-- [serac::view::{serac::view::Limits}::top_bytes]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.Limits.top_bytes
  (self : view.Limits) (part : (Std.Usize × Std.Usize × Std.U32)) :
  Result Std.Usize
  := do
  let i ← 4#usize * self.profile.cores.stages
  let (_, i1, _) := part
  let i2 ← i * i1
  seed_engine.wire.bytes i2 1#usize

/-- [serac::view::FIRST]
    Source: 'serac/src/view.rs' -/
@[global_simps, irreducible]
def _root_.serac.view.FIRST : Result Std.Usize := 64#usize + seed_engine.prime.Six.BYTES

/-- [serac::view::{serac::view::Limits}::sent_bytes]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.Limits.sent_bytes_loop.body
  (p : profile.Profile) (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i : Std.U64) (o : Option (Array Std.U8 64#usize))
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (top : Std.Usize)
  (places : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (top, places))
  | some b =>
    let (_, _, i1) ← Slice.index_usize parts b
    let i2 ← i1 >>> j
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let t ← Slice.index_usize parts b
      let i4 ←
        view.Limits.top_bytes
          { profile := p, window := v, slots := v1, without := i, kid := o } t
      let top1 ← top + i4
      let (_, i5, _) ← Slice.index_usize parts b
      let places1 ← places + i5
      ok (cont (iter1, top1, places1))
    else ok (cont (iter1, top, places))

/-- [serac::view::{serac::view::Limits}::sent_bytes]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.Limits.sent_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i : Std.U64) (o : Option (Array Std.U8 64#usize))
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize)
  (top : Std.Usize) (places : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, top1, places1) => view.Limits.sent_bytes_loop.body p v v1 i o
      parts j iter1 top1 places1)
    (iter, top, places)

/-- [serac::view::{serac::view::Limits}::sent_bytes]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.Limits.sent_bytes
  (self : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (step : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len parts
  let (top, places) ←
    view.Limits.sent_bytes_loop { start := 0#usize, «end» := i } self.profile
      self.window self.slots self.without self.kid parts j 0#usize 0#usize
  let b ←
    profile.Kind.Insts.CoreCmpPartialEqKind.eq self.profile.kind
      profile.Kind.First
  let (p, tags) ←
    if b
    then
      do
      let tags1 ← 64#usize * self.profile.cores.f
      ok (self.profile.cores, tags1)
    else ok (self.profile.cores, 0#usize)
  let b1 ← sealed.Profile.seals { self.profile with cores := p } step
  if b1
  then
    let i1 ← seed_engine.wire.bytes places 23#usize
    let i2 ← lift (UScalar.cast_fromBool .Usize (step = p.stages))
    let i3 ← 7#usize * i2
    let low ← i1 + i3
    let i4 ← self.profile.t - 1#usize
    let i5 ← 32#usize * i4
    let low1 ← if step = 0#usize
               then ok top
               else ok low
    i5 + low1
  else
    if step = 0#usize
    then ok top
    else
      if step <= p.stages
      then
        let i1 ← seed_engine.wire.bytes places 23#usize
        let i2 ← 7#usize + tags
        let i3 ← lift (UScalar.cast_fromBool .Usize (step = p.stages))
        let i4 ← i2 * i3
        i1 + i4
      else
        let i1 ← view.FIRST
        let i2 ← i1 + 32#usize
        let i3 ← p.f + 1#usize
        let i4 ← i2 * i3
        let i5 ← seed_engine.wire.bytes profile.NONCE 23#usize
        i4 + i5

/-- [serac::view::{serac::view::Limits}::reply_bytes]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.Limits.reply_bytes_loop.body
  (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (c : nunatak_cores.profile.Profile) (b : Bool)
  (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i2 : Std.U64) (o : Option (Array Std.U8 64#usize))
  (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done sum)
  | some b1 =>
    let t ← Slice.index_usize parts b1
    let i3 ←
      view.Limits.top_bytes
        {
          profile :=
            { kind := k, t := i, scale := i1, cores := c, sealed := b },
          window := v,
          slots := v1,
          without := i2,
          kid := o
        } t
    let sum1 ← sum + i3
    ok (cont (iter1, sum1))

/-- [serac::view::{serac::view::Limits}::reply_bytes]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.Limits.reply_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (k : profile.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (c : nunatak_cores.profile.Profile) (b : Bool)
  (v : alloc.vec.Vec (Std.I64 × Std.I64))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
  24#usize))) (i2 : Std.U64) (o : Option (Array Std.U8 64#usize))
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => view.Limits.reply_bytes_loop.body k i i1 c b v v1 i2
      o parts iter1 sum1)
    (iter, sum)

/-- [serac::view::{serac::view::Limits}::reply_bytes]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.Limits.reply_bytes
  (self : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (step : Std.Usize) :
  Result Std.Usize
  := do
  if step > 0#usize
  then
    let i ← nunatak_cores.profile.Profile.block self.profile.cores
    let i1 ← seed_engine.wire.bytes i 23#usize
    let i2 ←
      lift (UScalar.cast_fromBool .Usize (step = self.profile.cores.stages))
    let i3 ← 7#usize * i2
    i1 + i3
  else
    let i := Slice.len parts
    view.Limits.reply_bytes_loop { start := 0#usize, «end» := i }
      self.profile.kind self.profile.t self.profile.scale self.profile.cores
      self.profile.sealed self.window self.slots self.without self.kid parts
      0#usize

/-- [serac::view::mask_of]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.mask_of_loop.body
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (mask : Array Std.U64 24#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    24#usize)) (Array Std.U64 24#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some stage =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut mask)
    let i ← stage * block
    let a := Array.repeat 24#usize core.num.U64.MAX
    let s1 ← lift (Array.to_slice a)
    let s2 ← nunatak_cores.values.scatter_bits s i s1 0#usize 1#usize runs
    let mask1 := to_slice_mut_back s2
    ok (cont (iter1, mask1))

/-- [serac::view::mask_of]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.mask_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (block : Std.Usize)
  (mask : Array Std.U64 24#usize) :
  Result (Array Std.U64 24#usize)
  := do
  loop
    (fun (iter1, mask1) => view.mask_of_loop.body runs block iter1 mask1)
    (iter, mask)

/-- [serac::view::mask_of]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.mask_of
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (stages : Std.Usize)
  (block : Std.Usize) :
  Result (Array Std.U64 24#usize)
  := do
  let mask := Array.repeat 24#usize 0#u64
  view.mask_of_loop { start := 0#usize, «end» := stages } runs block mask

/-- [serac::view::{serac::view::Limits}::new]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.Limits.new_loop0.body
  (ranges : alloc.vec.Vec nunatak_cores.profile.Range)
  (iter : core.ops.range.Range Std.Usize)
  (window : alloc.vec.Vec (Std.I64 × Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.I64 × Std.I64))) (alloc.vec.Vec (Std.I64 × Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done window)
  | some l =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        nunatak_cores.profile.Range) ranges l
    let window1 ← alloc.vec.Vec.push window r.block
    ok (cont (iter1, window1))

/-- [serac::view::{serac::view::Limits}::new]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.Limits.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (window : alloc.vec.Vec (Std.I64 × Std.I64))
  (ranges : alloc.vec.Vec nunatak_cores.profile.Range) :
  Result (alloc.vec.Vec (Std.I64 × Std.I64))
  := do
  loop
    (fun (iter1, window1) => view.Limits.new_loop0.body ranges iter1 window1)
    (iter, window)

/-- [serac::view::{serac::view::Limits}::new]: loop body 1:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.Limits.new_loop1.body
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array
  Std.U64 24#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64 24#usize))))
    (alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64
    24#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let i9 ←
      nunatak_cores.profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let runs ←
      nunatak_cores.profile.Profile.runs
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } i9 s
    let i10 ←
      nunatak_cores.profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let mask ← view.mask_of runs i2 i10
    let slots1 ← alloc.vec.Vec.push slots (runs, mask)
    ok (cont (iter1, slots1))

/-- [serac::view::{serac::view::Limits}::new]: loop 1:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.Limits.new_loop1
  (iter : core.ops.range.Range Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (slots : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array
  Std.U64 24#usize))) :
  Result (alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array
    Std.U64 24#usize)))
  := do
  loop
    (fun (iter1, slots1) => view.Limits.new_loop1.body f i i1 i2 i3 i4 i5 i6 a
      i7 i8 b iter1 slots1)
    (iter, slots)

/-- [serac::view::{serac::view::Limits}::new]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.Limits.new (profile1 : profile.Profile) : Result view.Limits := do
  let (_, ranges) ← nunatak_cores.profile.Profile.places profile1.cores
  let i ← nunatak_cores.profile.Profile.block profile1.cores
  let window ←
    view.Limits.new_loop0 { start := 0#usize, «end» := i } (alloc.vec.Vec.new
      (Std.I64 × Std.I64)) ranges
  let slots ←
    view.Limits.new_loop1 { start := 0#usize, «end» := profile1.cores.slots }
      profile1.cores.form profile1.cores.n profile1.cores.f
      profile1.cores.stages profile1.cores.nonce_digits
      profile1.cores.block_digits profile1.cores.middle
      profile1.cores.cell_bits profile1.cores.masks profile1.cores.slots
      profile1.cores.approvers profile1.cores.sealed (alloc.vec.Vec.new
      ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array Std.U64 24#usize)))
  ok { profile := profile1, window, slots, without := 0#u64, kid := none }

/-- [serac::view::{serac::view::View}::new]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.View.new
  (limits : view.Limits) (difference : Slice Std.U32)
  (mu : Array Std.U8 64#usize) (signers : Std.U32) :
  Result view.View
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 difference
  let v1 ← profile.Profile.parts limits.profile signers
  let i ← 4#usize * profile.CORE
  let i1 ← i / 64#usize
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat 6#usize a
  let a2 := Array.repeat 64#usize 0#u8
  let a3 := Array.repeat 256#usize 0#u32
  let a4 := Array.repeat 128#usize 0#i64
  let v3 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.CORE
  ok
    {
      mu,
      difference := v,
      parts := v1,
      top := v2,
      w1 := a1,
      c_tilde := a2,
      c := a3,
      square := a4,
      low := v3,
      d := 0#u64
    }

/-- [serac::view::high]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.high_loop.body
  (top : Slice Std.U64) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some e =>
    let i ← e * profile.CORE
    let i1 ← i + l
    let i2 ← i1 / 64#usize
    let i3 ← Slice.index_usize top i2
    let i4 ← l % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< e
    let w1 ← w + i8
    ok (cont (iter1, w1))

/-- [serac::view::high]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.high_loop
  (iter : core.ops.range.Range Std.Usize) (top : Slice Std.U64) (l : Std.Usize)
  (w : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, w1) => view.high_loop.body top l iter1 w1)
    (iter, w)

/-- [serac::view::high]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.high
  (top : Slice Std.U64) (lead : Std.U32) (l : Std.Usize) : Result Std.U32 := do
  let w ← view.high_loop { start := 0#usize, «end» := 4#usize } top l lead
  ok (w &&& 15#u32)

/-- [serac::view::place_top]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.place_top_loop.body
  («from» : Std.Usize) (len : Std.Usize) (f : nunatak_cores.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (bits : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (top : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some i9 =>
    let i10 ← i9 / i2
    let i11 ← i10 * profile.CORE
    let i12 ← i9 % i2
    let i13 ←
      nunatak_cores.profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let i14 ← i12 * i13
    let i15 ← i11 + i14
    let i16 ← i15 + «from»
    let s := alloc.vec.Vec.deref bits
    let i17 ← i9 * len
    let top1 ← seed_engine.wire.copy_bits top i16 s i17 len
    ok (cont (iter1, top1))

/-- [serac::view::place_top]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.place_top_loop
  («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (top : Slice Std.U64)
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (bits : alloc.vec.Vec Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, top1) => view.place_top_loop.body «from» len f i i1 i2 i3 i4
      i5 i6 a i7 i8 b bits iter1 top1)
    (iter, top)

/-- [serac::view::place_top]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.place_top
  (top : Slice Std.U64) (limits : view.Limits)
  (part : (Std.Usize × Std.Usize × Std.U32)) (b : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let («from», len, _) := part
  let i ← 4#usize * limits.profile.cores.stages
  let i1 ← i * len
  let r ← seed_engine.wire.take_bits b i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← 4#usize * limits.profile.cores.stages
    let top1 ←
      view.place_top_loop «from» len { start := 0#usize, «end» := i2 } top
        limits.profile.cores.form limits.profile.cores.n limits.profile.cores.f
        limits.profile.cores.stages limits.profile.cores.nonce_digits
        limits.profile.cores.block_digits limits.profile.cores.middle
        limits.profile.cores.cell_bits limits.profile.cores.masks
        limits.profile.cores.slots limits.profile.cores.approvers
        limits.profile.cores.sealed val
    ok (core.result.Result.Ok (), top1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, top)

/-- [serac::view::{serac::view::View}::take_top]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.View.take_top_loop0.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) (limits : view.Limits)
  (reply : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (top : alloc.vec.Vec Std.U64) («at» : Std.Usize)
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize × (core.result.Result Unit seed_engine.Abort))
    ((alloc.vec.Vec Std.U64) × (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, state))
  | some b =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.U32)) v b
    let size ← view.Limits.top_bytes limits t
    let b1 ← core.result.Result.is_ok state
    let (top1, state1) ←
      if b1
      then
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut top)
        let t1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Std.Usize × Std.U32)) v b
        let i ← «at» + size
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
            { start := «at», «end» := i }
        let (state2, s2) ← view.place_top s limits t1 s1
        let top2 := deref_mut_back s2
        ok (top2, state2)
      else ok (top, state)
    let at1 ← «at» + size
    ok (cont (iter1, top1, at1, state1))

/-- [serac::view::{serac::view::View}::take_top]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.View.take_top_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) (limits : view.Limits)
  (reply : Slice Std.U8) (top : alloc.vec.Vec Std.U64) («at» : Std.Usize)
  (state : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec Std.U64) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, top1, at1, state1) => view.View.take_top_loop0.body v limits
      reply iter1 top1 at1 state1)
    (iter, top, «at», state)

/-- [serac::view::{serac::view::View}::take_top]: loop body 1:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.View.take_top_loop1.body
  (v : alloc.vec.Vec Std.U32) (top : alloc.vec.Vec Std.U64)
  (limits : view.Limits) (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) ((Array (Array Std.U32 256#usize) 6#usize) ×
    view.Limits))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, limits))
  | some l =>
    let s := alloc.vec.Vec.deref top
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
    let i1 ← i >>> limits.profile.cores.middle
    let i2 ← view.high s i1 l
    let i3 ← l / 256#usize
    let i4 ← l % 256#usize
    let (a1, index_mut_back) ← Array.index_mut_usize a i3
    let a2 ← Array.update a1 i4 i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [serac::view::{serac::view::View}::take_top]: loop 1:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.View.take_top_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (top : alloc.vec.Vec Std.U64) (a : Array (Array Std.U32 256#usize) 6#usize)
  (limits : view.Limits) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × view.Limits)
  := do
  loop
    (fun (iter1, a1) => view.View.take_top_loop1.body v top limits iter1 a1)
    (iter, a)

/-- [serac::view::{serac::view::View}::take_top]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.View.take_top
  (self : view.View) (limits : view.Limits) (reply : Slice Std.U8) :
  Result ((core.result.Result Bool seed_engine.Abort) × view.View)
  := do
  let i ← 4#usize * profile.CORE
  let i1 ← i / 64#usize
  let top ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := alloc.vec.Vec.len self.parts
  let (top1, state) ←
    view.View.take_top_loop0 { start := 0#usize, «end» := i2 } self.parts
      limits reply top 0#usize (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch state
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (a, limits1) ←
      view.View.take_top_loop1 { start := 0#usize, «end» := profile.CORE }
        self.difference top1 self.w1 limits
    let s ← lift (Array.to_slice a)
    let a1 ← mldsa.hash.commitment_hash mldsa.params.Set.MlDsa65 self.mu s
    let s1 ← lift (Array.to_slice a1)
    let (challenge, whole) ←
      mldsa.sample.try_challenge mldsa.params.Set.MlDsa65 s1
    let a2 ← mldsa.ring.centred challenge
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ a2 ]))
    let a3 ← key.correlation s2
    if whole
    then
      let i3 ← key.spread a3
      if i3 <= 1700#i64
      then
        ok (core.result.Result.Ok true,
          {
            self
              with
              top := top1, w1 := a, c_tilde := a1, c := challenge, square := a3
          })
      else
        let i4 ← rule.ADMITTED
        let b ← view.Limits.holds limits1 i4
        ok (core.result.Result.Ok (¬ b),
          {
            self
              with
              top := top1, w1 := a, c_tilde := a1, c := challenge, square := a3
          })
    else
      ok (core.result.Result.Ok false,
        {
          self
            with
            top := top1, w1 := a, c_tilde := a1, c := challenge, square := a3
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self)

/-- [serac::view::MARGIN]
    Source: 'serac/src/view.rs' -/
@[global_simps, irreducible]
def _root_.serac.view.MARGIN : Result Std.I64 := 16#i64 * 196#i64

/-- [serac::view::{serac::view::View}::take_low]: loop body 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop_body]
def _root_.serac.view.View.take_low_loop.body
  (v : alloc.vec.Vec (Std.I64 × Std.I64)) (sums : Slice Std.U32)
  («from» : Std.Usize) (q : Std.I64) (cell : Std.I64) (margin : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (self : view.View) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × view.View × Bool)
    (Bool × view.View))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, self))
  | some l =>
    let i ← Slice.index_usize sums l
    let i1 ← «from» + l
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.low i1
    let i2 ← Slice.index_usize sums l
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← «from» + l
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.difference i4
    let i6 ← lift (UScalar.hcast .I64 i5)
    let i7 ← cell * i6
    let i8 ← i3 + i7
    let low ← i8 % q
    let (below, above) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I64 ×
        Std.I64)) v l
    let i9 ← above + margin
    let (v1, b) ←
      if i9 <= low
      then
        do
        let i10 ← q - below
        let i11 ← i10 - margin
        let v2 := index_mut_back i
        ok (v2, decide (low < i11))
      else let v2 := index_mut_back i
           ok (v2, false)
    ok (cont (iter1, { self with low := v1 }, good && b))

/-- [serac::view::{serac::view::View}::take_low]: loop 0:
    Source: 'serac/src/view.rs' -/
@[rust_loop]
def _root_.serac.view.View.take_low_loop
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (v : alloc.vec.Vec (Std.I64 × Std.I64)) (sums : Slice Std.U32)
  («from» : Std.Usize) (q : Std.I64) (good : Bool) (cell : Std.I64)
  (margin : Std.I64) :
  Result (Bool × view.View)
  := do
  loop
    (fun (iter1, self1, good1) => view.View.take_low_loop.body v sums «from» q
      cell margin iter1 self1 good1)
    (iter, self, good)

/-- [serac::view::{serac::view::View}::take_low]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.View.take_low
  (self : view.View) (limits : view.Limits) (sums : Slice Std.U32)
  («from» : Std.Usize) :
  Result (Bool × view.View)
  := do
  let q ← lift (UScalar.hcast .I64 mldsa.ring.Q)
  let i ← q - 1#i64
  let i1 ← limits.profile.cores.middle + 4#usize
  let i2 ← i >>> i1
  let cell ← i2 * 16#i64
  let b ← view.Limits.holds limits rule.MARGIN
  let margin ← if b
               then view.MARGIN
               else ok 0#i64
  let i3 := Slice.len sums
  view.View.take_low_loop { start := 0#usize, «end» := i3 } self limits.window
    sums «from» q true cell margin

/-- [serac::view::{serac::view::View}::take]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.View.take
  (self : view.View) (limits : view.Limits) (step : Std.Usize)
  (reply : Slice Std.U8) :
  Result ((core.result.Result Bool seed_engine.Abort) × view.View)
  := do
  if step > limits.profile.cores.stages
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i := Slice.len reply
    let s := alloc.vec.Vec.deref self.parts
    let i1 ← view.Limits.reply_bytes limits s step
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      if step = 0#usize
      then view.View.take_top self limits reply
      else
        let n ← nunatak_cores.profile.Profile.block limits.profile.cores
        let i2 ← nunatak_cores.profile.Profile.block limits.profile.cores
        let len ← seed_engine.wire.bytes i2 23#usize
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» := len }
        let r ← seed_engine.wire.take_residues s1 n
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          if step = limits.profile.cores.stages
          then
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                { start := len }
            let r1 ← seed_engine.prime.take s2 1#usize
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let i3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.U64) val1 0#usize
              let s3 := alloc.vec.Vec.deref val
              let i4 ← step - 1#usize
              let i5 ← i4 * n
              let (b, self1) ←
                view.View.take_low { self with d := i3 } limits s3 i5
              ok (core.result.Result.Ok b, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Bool (core.convert.FromSame seed_engine.Abort) residual
              ok (r2, self)
          else
            let s2 := alloc.vec.Vec.deref val
            let i3 ← step - 1#usize
            let i4 ← i3 * n
            let (b, self1) ← view.View.take_low self limits s2 i4
            ok (core.result.Result.Ok b, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame seed_engine.Abort) residual
          ok (r1, self)

/-- [serac::sealed::{serac::view::Limits}::of]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Limits.of
  (self : view.Limits) (group : key.Group) : Result view.Limits := do
  let o ← core.bool.Bool.then_some group.profile.sealed group.kid
  ok { self with kid := o }

/-- [serac::sealed::{serac::view::Limits}::room]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Limits.room
  (self : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (step : Std.Usize) (me : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (Std.Usize × (alloc.vec.Vec Std.U8))
  := do
  let i ← view.Limits.sent_bytes self parts step me
  let i1 ← i + 8#usize
  let out1 ← alloc.vec.Vec.reserve Global out i1
  let i2 := alloc.vec.Vec.len out1
  ok (i2, out1)

/-- [serac::view::{impl core::clone::Clone for serac::view::Limits}::clone]:
    Source: 'serac/src/view.rs' -/
def _root_.serac.view.Limits.Insts.CoreCloneClone.clone
  (self : view.Limits) : Result view.Limits := do
  let p ← profile.Profile.Insts.CoreCloneClone.clone self.profile
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.I64 × Std.I64)) self.window
  let v1 ←
    alloc.vec.CloneVec.clone (BuiltinClone ((alloc.vec.Vec (Std.Usize ×
      Std.Usize)) × (Array Std.U64 24#usize))) self.slots
  let i ← lift (core.clone.impls.CloneU64.clone self.without)
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      64#usize core.clone.CloneU8) self.kid
  ok { profile := p, window := v, slots := v1, without := i, kid := o }

/-- Trait implementation: [serac::view::{impl core::clone::Clone for serac::view::Limits}]
    Source: 'serac/src/view.rs' -/
@[reducible]
def _root_.serac.view.Limits.Insts.CoreCloneClone : core.clone.Clone view.Limits := {
  clone := view.Limits.Insts.CoreCloneClone.clone
}

end serac
