-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.Rule
import Rust.NunatakCores.Funs.Values
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::new]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.Limits.new_loop0.body
  (group : key.Group) (iter : core.ops.range.Range Std.Usize)
  (t0 : Array (Array Std.I32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I32
    256#usize) 6#usize)) (key.Group × (Array (Array Std.I32 256#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group, t0))
  | some i =>
    let a ← Array.index_usize group.t i
    let (_, a1) ← mldsa.round.power2rounds a
    let a2 ← Array.update t0 i a1
    ok (cont (iter1, a2))

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::new]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.Limits.new_loop0
  (iter : core.ops.range.Range Std.Usize) (group : key.Group)
  (t0 : Array (Array Std.I32 256#usize) 6#usize) :
  Result (key.Group × (Array (Array Std.I32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, t01) => view.Limits.new_loop0.body group iter1 t01)
    (iter, t0)

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::new]: loop body 2:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.Limits.new_loop1_loop0.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (mask : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some stage =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut mask)
    let i9 ←
      profile.Profile.block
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
    let i10 ← stage * i9
    let a1 := Array.repeat 24#usize core.num.U64.MAX
    let s1 ← lift (Array.to_slice a1)
    let s2 ← values.scatter_bits s i10 s1 0#usize 1#usize runs
    let mask1 := deref_mut_back s2
    ok (cont (iter1, mask1))

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::new]: loop 2:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.Limits.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (mask : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, mask1) => view.Limits.new_loop1_loop0.body f i i1 i2 i3 i4 i5
      i6 a i7 i8 b runs iter1 mask1)
    (iter, mask)

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::new]: loop body 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.Limits.new_loop1.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
  (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.U64))))
    (alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let i9 ←
      profile.Profile.block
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
      profile.Profile.runs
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
    let i10 ← profile.CORE / 64#usize
    let mask ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i10
    let mask1 ←
      view.Limits.new_loop1_loop0 { start := 0#usize, «end» := i2 } f i i1 i2
        i3 i4 i5 i6 a i7 i8 b runs mask
    let slots1 ← alloc.vec.Vec.push slots (runs, mask1)
    ok (cont (iter1, slots1))

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::new]: loop 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.Limits.new_loop1
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (slots : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
  (alloc.vec.Vec Std.U64))) :
  Result (alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, slots1) => view.Limits.new_loop1.body f i i1 i2 i3 i4 i5 i6 a
      i7 i8 b iter1 slots1)
    (iter, slots)

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::new]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.Limits.new (group : key.Group) : Result view.Limits := do
  let a := Array.repeat 256#usize 0#i32
  let t0 := Array.repeat 6#usize a
  let (group1, t01) ←
    view.Limits.new_loop0 { start := 0#usize, «end» := 6#usize } group t0
  let slots ←
    view.Limits.new_loop1 { start := 0#usize, «end» := group1.profile.slots }
      group1.profile.form group1.profile.n group1.profile.f
      group1.profile.stages group1.profile.nonce_digits
      group1.profile.block_digits group1.profile.middle
      group1.profile.cell_bits group1.profile.masks group1.profile.slots
      group1.profile.approvers group1.profile.sealed (alloc.vec.Vec.new
      ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.U64)))
  let p ← profile.Profile.places group1.profile
  ok
    {
      profile := group1.profile,
      ranges := p,
      t0 := t01,
      slots,
      without := 0#u64
    }

/-- [nunatak_cores::view::{nunatak_cores::view::View}::new]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.new_loop.body
  (difference : Slice Std.U32) (p : profile.Profile) (q : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x0 : alloc.vec.Vec Std.U32)
  (high : alloc.vec.Vec Std.U8) (rest : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.I64))
    ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x0, high, rest))
  | some l =>
    let i ← Slice.index_usize difference l
    let d ← lift (UScalar.cast .U64 i)
    let b ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Exact
    if b
    then
      let i1 ← Slice.index_usize difference l
      let (j, remainder) ← values.grid i1 p.middle
      let i2 ← 16#u64 * d
      let i3 ← i2 % q
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          x0 l
      let i4 ← lift (UScalar.cast .U32 i3)
      let i5 ← j >>> p.middle
      let i6 ← lift (UScalar.cast .U8 i5)
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          high l
      let i7 ← lift (i6 &&& 15#u8)
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
          rest l
      let rest1 := index_mut_back2 remainder
      let high1 := index_mut_back1 i7
      let x01 := index_mut_back i4
      ok (cont (iter1, x01, high1, rest1))
    else
      let i1 ← q - 1#u64
      let i2 ← i1 >>> p.cell_bits
      let i3 ← 16#u64 * i2
      let i4 ← i3 * d
      let i5 ← i4 % q
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          x0 l
      let i6 ← lift (UScalar.cast .U32 i5)
      let i7 ← p.cell_bits - 4#usize
      let i8 ← d >>> i7
      let i9 ← lift (UScalar.cast .U8 i8)
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          high l
      let i10 ← lift (i9 &&& 15#u8)
      let high1 := index_mut_back1 i10
      let x01 := index_mut_back i6
      ok (cont (iter1, x01, high1, rest))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::new]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.new_loop
  (iter : core.ops.range.Range Std.Usize) (difference : Slice Std.U32)
  (p : profile.Profile) (q : Std.U64) (x0 : alloc.vec.Vec Std.U32)
  (high : alloc.vec.Vec Std.U8) (rest : alloc.vec.Vec Std.I64) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.I64))
  := do
  loop
    (fun (iter1, x01, high1, rest1) => view.View.new_loop.body difference p q
      iter1 x01 high1 rest1)
    (iter, x0, high, rest)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::new]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.new
  (limits : view.Limits) (difference : Slice Std.U32)
  (mu : Array Std.U8 64#usize) :
  Result view.View
  := do
  let q ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let x0 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.CORE
  let high ← alloc.vec.from_elem core.clone.CloneU8 0#u8 profile.CORE
  let rest ← alloc.vec.from_elem core.clone.CloneI64 0#i64 profile.CORE
  let (x01, high1, rest1) ←
    view.View.new_loop { start := 0#usize, «end» := profile.CORE } difference
      limits.profile q x0 high rest
  let zero := Array.repeat 256#usize 0#u32
  let a := Array.repeat 6#usize zero
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 6#usize zero
  let a3 := Array.repeat 5#usize zero
  ok
    {
      mu,
      x0 := x01,
      high := high1,
      rest := rest1,
      top := (alloc.vec.Vec.new Std.U8),
      w1 := a,
      c_tilde := a1,
      c := zero,
      low := a2,
      psi := a3
    }

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::at_nonce]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.Limits.at_nonce
  (self : view.Limits) (l : Std.Usize) : Result profile.Range := do
  let (v, _) := self.ranges
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice profile.Range) v l

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::holds]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.Limits.holds
  (self : view.Limits) (rule1 : Std.U64) : Result Bool := do
  ok true

/-- [nunatak_cores::view::{nunatak_cores::view::View}::nonce_passes]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.nonce_passes_loop.body
  (self : view.View) (p : profile.Profile)
  (p1 : ((alloc.vec.Vec profile.Range) × (alloc.vec.Vec profile.Range)))
  (a : Array (Array Std.I32 256#usize) 6#usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
  Std.U64))) (i : Std.U64) (p2 : profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some l =>
    let range ←
      view.Limits.at_nonce
        { profile := p, ranges := p1, t0 := a, slots := v, without := i } l
    let i1 ← l / 256#usize
    let i2 ← l % 256#usize
    let a1 ← Array.index_usize self.psi i1
    let i3 ← Array.index_usize a1 i2
    let psi ← lift (UScalar.hcast .I64 i3)
    let (i4, i5) := range.nonce
    let i6 ← 8#i64 * profile.BETA
    let i7 ← i5 + i6
    let b : Bool ←
      if i7 <= psi
      then
        do
        let i8 ← lift (UScalar.hcast .I64 mldsa.ring.Q)
        let i9 ← i8 - i4
        let i10 ← 8#i64 * profile.BETA
        let i11 ← i9 - i10
        ok (psi < i11)
      else ok false
    let b1 ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq p2.form profile.Form.Exact
    if b1
    then
      let (c0, _) := range.centres
      let (i8, _) ← profile.Profile.mask_sums p2
      let i9 ← profile.G + i8
      let i10 ← i9 - c0
      let i11 ← i10 - profile.BOUND
      let i12 ← 8#i64 * i11
      let i13 ← profile.Profile.t p2
      let i14 ← lift (UScalar.hcast .I64 i13)
      let i15 ← 7#i64 * i14
      let least ← i12 + i15
      let b2 : Bool ←
        if least <= psi
        then
          do
          let i16 ← profile.G - c0
          let i17 ← i16 + profile.BOUND
          let i18 ← 8#i64 * i17
          let i19 ← i18 - 6#i64
          ok (psi < i19)
        else ok false
      ok (cont (iter1, (good && b) && b2))
    else ok (cont (iter1, good && b))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::nonce_passes]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.nonce_passes_loop
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (p : profile.Profile)
  (p1 : ((alloc.vec.Vec profile.Range) × (alloc.vec.Vec profile.Range)))
  (a : Array (Array Std.I32 256#usize) 6#usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
  Std.U64))) (i : Std.U64) (p2 : profile.Profile) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => view.View.nonce_passes_loop.body self p p1 a v i p2
      iter1 good1)
    (iter, good)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::nonce_passes]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.nonce_passes
  (self : view.View) (limits : view.Limits) : Result Bool := do
  let good ←
    view.View.nonce_passes_loop { start := 0#usize, «end» := profile.NONCE }
      self limits.profile limits.ranges limits.t0 limits.slots limits.without
      limits.profile true
  if good
  then ok true
  else let i ← rule.NONCE_RANGE
       let b ← view.Limits.holds limits i
       ok (¬ b)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::low_part]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.low_part
  (self : view.View) (l : Std.Usize) : Result Std.I64 := do
  let i ← l / 256#usize
  let i1 ← l % 256#usize
  let a ← Array.index_usize self.low i
  let i2 ← Array.index_usize a i1
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) 
      self.x0 l
  let i4 ← mldsa.ring.add i2 i3
  ok (UScalar.hcast .I64 i4)

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::at_core]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.Limits.at_core
  (self : view.Limits) (l : Std.Usize) : Result profile.Range := do
  let (_, v) := self.ranges
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice profile.Range) v l

/-- [nunatak_cores::view::{nunatak_cores::view::View}::ends]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.ends
  (self : view.View) (limits : view.Limits) (l : Std.Usize) :
  Result (Std.I64 × Std.I64)
  := do
  let i ← view.View.low_part self l
  let i1 ← l / 256#usize
  let i2 ← l % 256#usize
  let a ← Array.index_usize self.w1 i1
  let i3 ← Array.index_usize a i2
  let i4 ← lift (UScalar.hcast .I64 i3)
  let i5 ← i + i4
  let i6 ← 8#i64 * profile.G
  let v ← i5 - i6
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq limits.profile.form
      profile.Form.Coarse
  if b
  then let i7 ← v >>> 4#i32
       let i8 ← v >>> 4#i32
       ok (i7, i8)
  else
    let r ← view.Limits.at_core limits l
    let (_, centre) := r.centres
    let i7 ← v >>> 4#i32
    let i8 ← i7 + centre
    let i9 ← profile.Profile.t limits.profile
    let i10 ← lift (UScalar.hcast .I64 i9)
    let i11 ← 15#i64 * i10
    let i12 ← i11 - v
    let i13 ← i12 >>> 4#i32
    let i14 ← -. i13
    let (_, i15) ← profile.Profile.mask_sums limits.profile
    let i16 ← i14 - i15
    let i17 ← i16 + centre
    ok (i8, i17)

/-- [nunatak_cores::view::OMEGA]
    Source: 'nunatak-cores/src/view.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.view.OMEGA : Std.Usize := 55#usize

/-- [nunatak_cores::view::GAMMA2]
    Source: 'nunatak-cores/src/view.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.view.GAMMA2 : Result Std.I64 := profile.G / 2#i64

/-- [nunatak_cores::view::{nunatak_cores::view::View}::hints_pass]: loop body 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.hints_pass_loop0_loop0.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.I64)
  (v3 : alloc.vec.Vec Std.U8) (a1 : Array (Array Std.U32 256#usize) 6#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U32 256#usize)
  (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (a5 : Array (Array Std.U32 256#usize) 5#usize) (p : profile.Profile)
  (p1 : ((alloc.vec.Vec profile.Range) × (alloc.vec.Vec profile.Range)))
  (a6 : Array (Array Std.I32 256#usize) 6#usize)
  (v4 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
  Std.U64))) (i : Std.U64) (i1 : Std.Usize) (shift : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let i2 ← 256#usize * i1
    let i3 ← i2 + j
    let (most, least) ←
      view.View.ends
        {
          mu := a,
          x0 := v,
          high := v1,
          rest := v2,
          top := v3,
          w1 := a1,
          c_tilde := a2,
          c := a3,
          low := a4,
          psi := a5
        } { profile := p, ranges := p1, t0 := a6, slots := v4, without := i }
        i3
    let i4 ← Array.index_usize shift j
    let i5 ← lift (IScalar.cast .I64 i4)
    let i6 ← most + i5
    let i7 ← view.GAMMA2
    let b : Bool ←
      if i6 > i7
      then ok true
      else
        do
        let i8 ← Array.index_usize shift j
        let i9 ← lift (IScalar.cast .I64 i8)
        let i10 ← least + i9
        let i11 ← view.GAMMA2
        let i12 ← -. i11
        ok (i10 <= i12)
    let i8 ← lift (UScalar.cast_fromBool .Usize b)
    let count1 ← count + i8
    ok (cont (iter1, count1))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::hints_pass]: loop 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.hints_pass_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.I64) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array (Array Std.U32 256#usize) 6#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U32 256#usize) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (a5 : Array (Array Std.U32 256#usize) 5#usize) (p : profile.Profile)
  (p1 : ((alloc.vec.Vec profile.Range) × (alloc.vec.Vec profile.Range)))
  (a6 : Array (Array Std.I32 256#usize) 6#usize)
  (v4 : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
  Std.U64))) (i : Std.U64) (count : Std.Usize) (i1 : Std.Usize)
  (shift : Array Std.I32 256#usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => view.View.hints_pass_loop0_loop0.body a v v1 v2 v3
      a1 a2 a3 a4 a5 p p1 a6 v4 i i1 shift iter1 count1)
    (iter, count)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::hints_pass]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.hints_pass_loop0.body
  (self : view.View) (limits : view.Limits)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (view.Limits × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (limits, count))
  | some i =>
    let a ← Array.index_usize limits.t0 i
    let shift ← mldsa.ring.challenge_times self.c a
    let count1 ←
      view.View.hints_pass_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        self.mu self.x0 self.high self.rest self.top self.w1 self.c_tilde
        self.c self.low self.psi limits.profile limits.ranges limits.t0
        limits.slots limits.without count i shift
    ok (cont (iter1, count1))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::hints_pass]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.hints_pass_loop0
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (limits : view.Limits) (count : Std.Usize) :
  Result (view.Limits × Std.Usize)
  := do
  loop
    (fun (iter1, count1) => view.View.hints_pass_loop0.body self limits iter1
      count1)
    (iter, count)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::hints_pass]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.hints_pass
  (self : view.View) (limits : view.Limits) : Result Bool := do
  let (limits1, count) ←
    view.View.hints_pass_loop0 { start := 0#usize, «end» := 6#usize } self
      limits 0#usize
  if count <= view.OMEGA
  then ok true
  else let i ← rule.HINTS
       let b ← view.Limits.holds limits1 i
       ok (¬ b)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::block_passes]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.block_passes_loop.body
  (limits : view.Limits) (margin : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (self : view.View) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × view.View × Bool)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some l =>
    let low ← view.View.low_part self l
    let r ← view.Limits.at_core limits l
    let (below, above) := r.block
    let i ← rule.REMAINDER
    let b ← view.Limits.holds limits i
    let (self1, rest) ←
      if b
      then
        do
        let rest1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
            self.rest l
        ok (self, rest1)
      else ok (self, 0#i64)
    let i1 ← rest + above
    let i2 ← i1 + margin
    let b1 : Bool ←
      if i2 <= low
      then
        do
        let i3 ← lift (UScalar.hcast .I64 mldsa.ring.Q)
        let i4 ← rest + i3
        let i5 ← i4 - below
        let i6 ← i5 - margin
        ok (low < i6)
      else ok false
    let b2 ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq limits.profile.form
        profile.Form.Exact
    if b2
    then
      let i3 ← rule.MASK_RANGE
      let b3 ← view.Limits.holds limits i3
      if b3
      then
        let (most, least) ← view.View.ends self1 limits l
        let i4 ← view.GAMMA2
        let i5 ← profile.BETA - i4
        let b4 : Bool ←
          if least > i5
          then
            do
            let i6 ← view.GAMMA2
            let i7 ← i6 - profile.BETA
            ok (most < i7)
          else ok false
        ok (cont (iter1, self1, (good && b1) && b4))
      else ok (cont (iter1, self1, good && b1))
    else ok (cont (iter1, self1, good && b1))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::block_passes]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.block_passes_loop
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (limits : view.Limits) (margin : Std.I64) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, self1, good1) => view.View.block_passes_loop.body limits
      margin iter1 self1 good1)
    (iter, self, good)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::block_passes]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.block_passes
  (self : view.View) (limits : view.Limits) («from» : Std.Usize)
  (n : Std.Usize) :
  Result Bool
  := do
  let i ← rule.MARGIN
  let b ← view.Limits.holds limits i
  let margin ← if b
               then 16#i64 * profile.BETA
               else ok 0#i64
  let i1 ← «from» + n
  view.View.block_passes_loop { start := «from», «end» := i1 } self limits
    margin true

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take_top]: loop body 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.take_top_loop0_loop0.body
  (reply : Slice Std.U8) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some e =>
    let i ← e * profile.CORE
    let i1 ← i / 8#usize
    let i2 ← l / 8#usize
    let i3 ← i1 + i2
    let i4 ← Slice.index_usize reply i3
    let i5 ← l % 8#usize
    let i6 ← i4 >>> i5
    let i7 ← lift (i6 &&& 1#u8)
    let i8 ← i7 <<< e
    let w1 ← w + i8
    ok (cont (iter1, w1))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take_top]: loop 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.take_top_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (l : Std.Usize) (w : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, w1) => view.View.take_top_loop0_loop0.body reply l iter1 w1)
    (iter, w)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take_top]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.take_top_loop0.body
  (reply : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : view.View) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × view.View) view.View)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.high l
    let w1 ←
      view.View.take_top_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        reply l w
    let i ← lift (UScalar.cast .U32 w1)
    let i1 ← l / 256#usize
    let i2 ← l % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize self.w1 i1
    let i3 ← lift (i &&& 15#u32)
    let a1 ← Array.update a i2 i3
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with w1 := a2 }))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take_top]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.take_top_loop0
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (reply : Slice Std.U8) :
  Result view.View
  := do
  loop
    (fun (iter1, self1) => view.View.take_top_loop0.body reply iter1 self1)
    (iter, self)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take_top]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.take_top
  (self : view.View) (reply : Slice Std.U8) : Result (Bool × view.View) := do
  let self1 ←
    view.View.take_top_loop0 { start := 0#usize, «end» := profile.CORE } self
      reply
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 reply
  let s ← lift (Array.to_slice self1.w1)
  let a ← mldsa.hash.commitment_hash mldsa.params.Set.MlDsa65 self1.mu s
  let s1 ← lift (Array.to_slice a)
  let (c, whole) ← mldsa.sample.try_challenge mldsa.params.Set.MlDsa65 s1
  ok (whole, { self1 with top := v, c_tilde := a, c })

/-- [nunatak_cores::view::TOP_BYTES]
    Source: 'nunatak-cores/src/view.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.view.TOP_BYTES : Result Std.Usize := do
  let i ← 4#usize * profile.CORE
  i / 8#usize

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::reply_bytes]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.Limits.reply_bytes
  (self : view.Limits) (step : Std.Usize) : Result Std.Usize := do
  if step = 0#usize
  then view.TOP_BYTES
  else
    if step <= self.profile.stages
    then
      let i ← profile.Profile.block self.profile
      seed_engine.wire.bytes i 23#usize
    else seed_engine.wire.bytes profile.NONCE 23#usize

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.take_loop0.body
  (sums : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : view.View) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × view.View) view.View)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sums
        l
    let i1 ← l / 256#usize
    let i2 ← l % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize self.psi i1
    let a1 ← Array.update a i2 i
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with psi := a2 }))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.take_loop0
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (sums : alloc.vec.Vec Std.U32) :
  Result view.View
  := do
  loop
    (fun (iter1, self1) => view.View.take_loop0.body sums iter1 self1)
    (iter, self)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take]: loop body 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.take_loop1.body
  (sums : alloc.vec.Vec Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : view.View) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × view.View) view.View)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ← l - «from»
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sums
        i
    let i2 ← l / 256#usize
    let i3 ← l % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize self.low i2
    let a1 ← Array.update a i3 i1
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with low := a2 }))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take]: loop 1:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.take_loop1
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (sums : alloc.vec.Vec Std.U32) («from» : Std.Usize) :
  Result view.View
  := do
  loop
    (fun (iter1, self1) => view.View.take_loop1.body sums «from» iter1 self1)
    (iter, self)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::take]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.take
  (self : view.View) (limits : view.Limits) (step : Std.Usize)
  (reply : Slice Std.U8) :
  Result ((core.result.Result Bool seed_engine.Abort) × view.View)
  := do
  let n ← profile.Profile.block limits.profile
  let i := Slice.len reply
  let i1 ← view.Limits.reply_bytes limits step
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    if step = 0#usize
    then
      let (b, self1) ← view.View.take_top self reply
      ok (core.result.Result.Ok b, self1)
    else
      if step > limits.profile.stages
      then
        let r ← seed_engine.wire.take_residues reply profile.NONCE
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let self1 ←
            view.View.take_loop0 { start := 0#usize, «end» := profile.NONCE }
              self val
          let b ← view.View.nonce_passes self1 limits
          ok (core.result.Result.Ok b, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame seed_engine.Abort) residual
          ok (r1, self)
      else
        let r ← seed_engine.wire.take_residues reply n
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i2 ← step - 1#usize
          let «from» ← i2 * n
          let i3 ← «from» + n
          let self1 ←
            view.View.take_loop1 { start := «from», «end» := i3 } self val
              «from»
          let b ← view.View.block_passes self1 limits «from» n
          if b
          then
            if step < limits.profile.stages
            then ok (core.result.Result.Ok true, self1)
            else
              let b1 ← view.View.hints_pass self1 limits
              ok (core.result.Result.Ok b1, self1)
          else ok (core.result.Result.Ok false, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame seed_engine.Abort) residual
          ok (r1, self)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::response]: loop body 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.view.View.response_loop.body
  (self : view.View) (p : profile.Profile)
  (p1 : ((alloc.vec.Vec profile.Range) × (alloc.vec.Vec profile.Range)))
  (a : Array (Array Std.I32 256#usize) 6#usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
  Std.U64))) (i : Std.U64) (g : Slice Std.U8) (released : Slice Std.U32)
  (p2 : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize) × Bool) ((Array (Array Std.U32 256#usize) 5#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, whole))
  | some l =>
    let i1 ← Slice.index_usize released l
    let sum ← lift (UScalar.hcast .I64 i1)
    let r ←
      view.Limits.at_nonce
        { profile := p, ranges := p1, t0 := a, slots := v, without := i } l
    let (i2, _) := r.centres
    let centre ← i2 - profile.G
    let b ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq p2.form profile.Form.Coarse
    let sum1 ←
      if b
      then
        do
        let i3 ← profile.Profile.t p2
        let i4 ← lift (UScalar.cast .U64 i3)
        let shift ← 32#u64 * i4
        let o1 ← profile.Profile.release_bits p2
        let bits ← lift (core.option.Option.unwrap_or o1 23#usize)
        let i5 ← Slice.index_usize released l
        let i6 ← lift (UScalar.cast .U64 i5)
        let i7 ← i6 + shift
        let i8 ← 1#u64 <<< bits
        let i9 ← i8 - 1#u64
        let i10 ← lift (i7 &&& i9)
        let i11 ← lift (UScalar.hcast .I64 i10)
        let i12 ← lift (UScalar.hcast .I64 shift)
        i11 - i12
      else ok sum
    let i3 ← l / 256#usize
    let i4 ← l % 256#usize
    let a1 ← Array.index_usize self.psi i3
    let i5 ← Array.index_usize a1 i4
    let i6 ← lift (UScalar.hcast .I64 i5)
    let i7 ← Slice.index_usize g l
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← i6 + i8
    let top ← i9 - sum1
    let i10 ← lift (top &&& 7#i64)
    let i11 ← top >>> 3#i32
    let i12 ← i11 + centre
    let i13 ← mldsa.ring.reduce_signed i12
    let i14 ← l / 256#usize
    let i15 ← l % 256#usize
    let (a2, index_mut_back) ← Array.index_mut_usize z i14
    let a3 ← Array.update a2 i15 i13
    let a4 := index_mut_back a3
    ok (cont (iter1, a4, whole && (i10 = 0#i64)))

/-- [nunatak_cores::view::{nunatak_cores::view::View}::response]: loop 0:
    Source: 'nunatak-cores/src/view.rs' -/
@[rust_loop]
def _root_.nunatak_cores.view.View.response_loop
  (iter : core.ops.range.Range Std.Usize) (self : view.View)
  (p : profile.Profile)
  (p1 : ((alloc.vec.Vec profile.Range) × (alloc.vec.Vec profile.Range)))
  (a : Array (Array Std.I32 256#usize) 6#usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec
  Std.U64))) (i : Std.U64) (g : Slice Std.U8) (released : Slice Std.U32)
  (p2 : profile.Profile) (z : Array (Array Std.U32 256#usize) 5#usize)
  (whole : Bool) :
  Result ((Array (Array Std.U32 256#usize) 5#usize) × Bool)
  := do
  loop
    (fun (iter1, z1, whole1) => view.View.response_loop.body self p p1 a v i g
      released p2 iter1 z1 whole1)
    (iter, z, whole)

/-- [nunatak_cores::view::{nunatak_cores::view::View}::response]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.View.response
  (self : view.View) (limits : view.Limits) (g : Slice Std.U8)
  (released : Slice Std.U32) :
  Result (Option (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  let (z1, whole) ←
    view.View.response_loop { start := 0#usize, «end» := profile.NONCE } self
      limits.profile limits.ranges limits.t0 limits.slots limits.without g
      released limits.profile z true
  if whole
  then ok (some z1)
  else ok none

/-- [nunatak_cores::view::{nunatak_cores::view::Limits}::sent_bytes]:
    Source: 'nunatak-cores/src/view.rs' -/
def _root_.nunatak_cores.view.Limits.sent_bytes
  (self : view.Limits) (step : Std.Usize) : Result Std.Usize := do
  if step <= self.profile.stages
  then view.Limits.reply_bytes self step
  else
    let i ← self.profile.stages + 1#usize
    if step = i
    then
      let i1 ← view.Limits.reply_bytes self step
      let i2 ← 64#usize * self.profile.f
      i1 + i2
    else
      let o ← profile.Profile.release_bits self.profile
      let i1 ← lift (core.option.Option.unwrap_or o 23#usize)
      seed_engine.wire.bytes profile.NONCE i1

end nunatak_cores
