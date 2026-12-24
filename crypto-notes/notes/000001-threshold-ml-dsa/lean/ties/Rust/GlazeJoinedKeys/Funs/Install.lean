-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
import Rust.GlazeJoinedKeys.Funs.Keys
import Rust.GlazeJoinedKeys.Funs.Rows
import Rust.GlazeJoinedKeys.Funs.Steer
import Rust.Std.Extra.Euclid
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::install::two_bytes]: loop body 0:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.two_bytes_loop.body
  (mask : Std.U16) (b : Array Std.U8 512#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    256#usize)) (Array Std.U16 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Array.index_usize b i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize b i4
    let i6 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i2, i5 ]))
    let i7 ← lift (i6 &&& mask)
    let a ← Array.update out i i7
    ok (cont (iter1, a))

/-- [glaze_joined::install::two_bytes]: loop 0:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.two_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Std.U16)
  (b : Array Std.U8 512#usize) (out : Array Std.U16 256#usize) :
  Result (Array Std.U16 256#usize)
  := do
  loop
    (fun (iter1, out1) => install.two_bytes_loop.body mask b iter1 out1)
    (iter, out)

/-- [glaze_joined::install::two_bytes]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.two_bytes
  (d : glaze.draw.Draw) (mask : Std.U16) :
  Result ((Array Std.U16 256#usize) × glaze.draw.Draw)
  := do
  let b := Array.repeat 512#usize 0#u8
  let out := Array.repeat 256#usize 0#u16
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let b1 := to_slice_mut_back s1
  let out1 ←
    install.two_bytes_loop { start := 0#usize, «end» := 256#usize } mask b1 out
  ok (out1, d1)

/-- [glaze_joined::install::trial]: loop body 0:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.trial_loop0.body
  (row : rows.Row) (iter : core.ops.range.Range Std.Usize)
  (d : glaze.draw.Draw) (x : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.U16 256#usize))) (glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.U16 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, x))
  | some _ =>
    let i ← 1#u16 <<< row.core.cell_bits
    let i1 ← i - 1#u16
    let (a, d1) ← install.two_bytes d i1
    let x1 ← alloc.vec.Vec.push x a
    ok (cont (iter1, d1, x1))

/-- [glaze_joined::install::trial]: loop 0:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.trial_loop0
  (row : rows.Row) (iter : core.ops.range.Range Std.Usize)
  (d : glaze.draw.Draw) (x : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (glaze.draw.Draw × (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, d1, x1) => install.trial_loop0.body row iter1 d1 x1)
    (iter, d, x)

/-- [glaze_joined::install::trial]: loop body 2:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.trial_loop1_loop0.body
  (i : Std.Usize) (low : Array Std.U16 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t0)
  | some j =>
    let i1 ← Array.index_usize low j
    let i2 ← lift (UScalar.hcast .I64 i1)
    let value ← i2 - 4095#i64
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t0 i
    let a1 ← Array.update a j value
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze_joined::install::trial]: loop 2:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.trial_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (i : Std.Usize)
  (low : Array Std.U16 256#usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, t01) => install.trial_loop1_loop0.body i low iter1 t01)
    (iter, t0)

/-- [glaze_joined::install::trial]: loop body 1:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.trial_loop1.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))) (glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, t0))
  | some i =>
    let (low, d1) ← install.two_bytes d 8191#u16
    let t01 ←
      install.trial_loop1_loop0 { start := 0#usize, «end» := 256#usize } t0 i
        low
    ok (cont (iter1, d1, t01))

/-- [glaze_joined::install::trial]: loop 1:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.trial_loop1
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (glaze.draw.Draw × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, d1, t01) => install.trial_loop1.body iter1 d1 t01)
    (iter, d, t0)

/-- [glaze_joined::install::trial]: loop body 3:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.trial_loop2.body
  (row : rows.Row) (pick : steer.Pick) (y : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (pass : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (steer.Pick ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, pass))
  | some i =>
    let i1 ← Array.index_usize y i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) pick.offset 0#usize
    let i2 ← Array.index_usize a i
    let i3 ← i1 + i2
    let i4 ← core.num.I64.abs i3
    let i5 ← glaze.params.Format.beta row.core.format
    let i6 ← glaze.fips.GAMMA1
    let i7 ← i6 - i5
    ok (cont (iter1, pass && (i4 < i7)))

/-- [glaze_joined::install::trial]: loop 3:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.trial_loop2
  (row : rows.Row) (iter : core.ops.range.Range Std.Usize) (pick : steer.Pick)
  (y : Array Std.I64 256#usize) (pass : Bool) :
  Result (steer.Pick × Bool)
  := do
  loop
    (fun (iter1, pass1) => install.trial_loop2.body row pick y iter1 pass1)
    (iter, pass)

/-- [glaze_joined::install::trial]: loop body 5:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.trial_loop3_loop0.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let i1 ← Array.index_usize a j
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← Array.index_usize e j
    let i4 ← i2 - i3
    let i5 ← Array.index_usize ct0 j
    let i6 ← i4 + i5
    let i7 ← core.num.I64.rem_euclid i6 glaze.params.Q
    let i8 ← lift (IScalar.hcast .U32 i7)
    let a1 ← Array.update seen j i8
    ok (cont (iter1, a1))

/-- [glaze_joined::install::trial]: loop 5:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.trial_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (seen : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, seen1) => install.trial_loop3_loop0.body v i e ct0 iter1
      seen1)
    (iter, seen)

/-- [glaze_joined::install::trial]: loop body 6:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.trial_loop3_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let i1 ← Array.index_usize a j
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← Array.index_usize e j
    let i4 ← i2 - i3
    let i5 ← Array.index_usize ct0 j
    let i6 ← i4 + i5
    let i7 ← core.num.I64.rem_euclid i6 glaze.params.Q
    let i8 ← lift (IScalar.hcast .U32 i7)
    let a1 ← Array.update seen j i8
    ok (cont (iter1, a1))

/-- [glaze_joined::install::trial]: loop 6:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.trial_loop3_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (i : Std.Usize)
  (e : Array Std.I64 256#usize) (ct0 : Array Std.I64 256#usize)
  (seen : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, seen1) => install.trial_loop3_loop1.body v i e ct0 iter1
      seen1)
    (iter, seen)

/-- [glaze_joined::install::trial]: loop body 4:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.trial_loop3.body
  (row : rows.Row) (set : mldsa.params.Set)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (pick : steer.Pick)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw) (pass : Bool)
  (ones : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    Bool × Std.Usize) (steer.Pick × Bool × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, pass, ones))
  | some i =>
    if i = 0#usize
    then
      let (e, d1) ← glaze.centred.noise d row.core.dev0
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) t0 i
      let ct0 ← glaze.ring.mul_sparse pick.c a
      let seen := Array.repeat 256#usize 0#u32
      let seen1 ←
        install.trial_loop3_loop0 { start := 0#usize, «end» := 256#usize } v i
          e ct0 seen
      let a1 ← mldsa.round.high_bits set seen1
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i
      let hint ← mldsa.round.differences a1 a2
      let a3 ← mldsa.round.use_hints set hint seen1
      let a4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a3 a4
      let i1 ← mldsa.round.weight hint
      let i2 ← lift (UScalar.cast .Usize i1)
      let ones1 ← ones + i2
      ok (cont (iter1, d1, pass && b, ones1))
    else
      let (e, d1) ← glaze.centred.noise d row.core.dev2
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) t0 i
      let ct0 ← glaze.ring.mul_sparse pick.c a
      let seen := Array.repeat 256#usize 0#u32
      let seen1 ←
        install.trial_loop3_loop1 { start := 0#usize, «end» := 256#usize } v i
          e ct0 seen
      let a1 ← mldsa.round.high_bits set seen1
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i
      let hint ← mldsa.round.differences a1 a2
      let a3 ← mldsa.round.use_hints set hint seen1
      let a4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) pick.w1 i
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a3 a4
      let i1 ← mldsa.round.weight hint
      let i2 ← lift (UScalar.cast .Usize i1)
      let ones1 ← ones + i2
      ok (cont (iter1, d1, pass && b, ones1))

/-- [glaze_joined::install::trial]: loop 4:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.trial_loop3
  (row : rows.Row) (iter : core.ops.range.Range Std.Usize)
  (set : mldsa.params.Set) (d : glaze.draw.Draw)
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) (pick : steer.Pick)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (pass : Bool)
  (ones : Std.Usize) :
  Result (steer.Pick × Bool × Std.Usize)
  := do
  loop
    (fun (iter1, d1, pass1, ones1) => install.trial_loop3.body row set t0 pick
      v iter1 d1 pass1 ones1)
    (iter, d, pass, ones)

/-- [glaze_joined::install::trial]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.trial
  (table : steer.Table) (row : rows.Row) (bd : Array Std.U8 64#usize)
  (r : Std.U16) :
  Result ((Bool × (Array Std.U8 64#usize)) × steer.Table)
  := do
  let k ← glaze.params.Format.k row.core.format
  let set ← glaze.params.Format.set row.core.format
  let s ← lift (Array.to_slice bd)
  let v ← rows.record row
  let s1 := alloc.vec.Vec.deref v
  let a ← lift (core.num.U16.to_le_bytes r)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/rate") s3
  let mu := Array.repeat 64#usize 0#u8
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut mu)
  let (d1, s5) ← glaze.draw.Draw.fill d s4
  let x := alloc.vec.Vec.with_capacity (Array Std.U16 256#usize) k
  let a1 := Array.repeat 256#usize 0#i64
  let t0 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 k
  let mu1 := to_slice_mut_back s5
  let (d2, x1) ← install.trial_loop0 row { start := 0#usize, «end» := k } d1 x
  let (d3, t01) ← install.trial_loop1 { start := 0#usize, «end» := k } d2 t0
  let s6 := alloc.vec.Vec.deref t01
  let table1 ← steer.Table.set_t0 table s6
  let s7 := alloc.vec.Vec.deref x1
  let o ← steer.steer_with_image table1 mu1 s7
  match o with
  | none => let a2 := Array.repeat 64#usize 0#u8
            ok ((false, a2), table1)
  | some both =>
    let (pick, v1) := both
    let (y, d4) ← glaze.centred.noise d3 row.core.dev1
    let (pick1, pass) ←
      install.trial_loop2 row { start := 0#usize, «end» := 256#usize } pick y
        true
    let (pick2, pass1, ones) ←
      install.trial_loop3 row { start := 0#usize, «end» := k } set d4 t01 pick1
        v1 pass 0#usize
    if pass1
    then
      let i ← glaze.params.Format.omega row.core.format
      ok ((ones <= i, pick2.c_tilde), table1)
    else ok ((false, pick2.c_tilde), table1)

/-- [glaze_joined::install::rate]: loop body 0:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.install.rate_loop.body
  (f : glaze.params.Format) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32) (i9 : Std.Usize)
  (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64) (i13 : Std.I64)
  (i14 : Std.I64) (i15 : Std.I64) (i16 : Std.Usize) (i17 : Std.I64)
  (i18 : Std.U32) (i19 : Std.U32) (a1 : Array Std.I64 2#usize) (f1 : form.Form)
  (bd : Array Std.U8 64#usize) (bytes : Std.Usize) (table : steer.Table)
  (count : Std.I64) (picks : alloc.vec.Vec Std.U8) (r : Std.Usize) :
  Result (ControlFlow (steer.Table × Std.I64 × (alloc.vec.Vec Std.U8) ×
    Std.Usize) (steer.Table × Std.I64 × (alloc.vec.Vec Std.U8)))
  := do
  if r < rows.TRIALS
  then
    let i20 ← rows.TRIALS - r
    let i21 ← lift (UScalar.hcast .I64 i20)
    let i22 ← count + i21
    if i22 >= i12
    then
      let i23 ← lift (UScalar.cast .U16 r)
      let ((pass, pick), table1) ←
        install.trial table
          {
            core :=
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
                chain := i7,
                cell_bits := i8,
                per_block := i9,
                number := i10,
                dev0 := i11,
                bar := i12
              },
            b5 := i13,
            m1 := i14,
            slack := i15,
            comb := i16,
            d0 := i17,
            centrings := i18,
            moves := i19,
            groups := a1,
            form := f1
          } bd i23
      let i24 ← lift (IScalar.cast_fromBool .I64 pass)
      let count1 ← count + i24
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) pick
          { «end» := bytes }
      let picks1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 picks s
      let r1 ← r + 1#usize
      ok (cont (table1, count1, picks1, r1))
    else ok (done (table, count, picks))
  else ok (done (table, count, picks))

/-- [glaze_joined::install::rate]: loop 0:
    Source: 'glaze/joined/src/install.rs' -/
@[rust_loop]
def _root_.glaze_joined.install.rate_loop
  (table : steer.Table) (f : glaze.params.Format) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.I64 2#usize) (i3 : Std.I64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : Std.Usize) (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64)
  (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.I64) (i16 : Std.Usize)
  (i17 : Std.I64) (i18 : Std.U32) (i19 : Std.U32) (a1 : Array Std.I64 2#usize)
  (f1 : form.Form) (bd : Array Std.U8 64#usize) (bytes : Std.Usize)
  (count : Std.I64) (picks : alloc.vec.Vec Std.U8) (r : Std.Usize) :
  Result (steer.Table × Std.I64 × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (table1, count1, picks1, r1) => install.rate_loop.body f i i1 i2 a i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 a1 f1 bd bytes
      table1 count1 picks1 r1)
    (table, count, picks, r)

/-- [glaze_joined::install::rate]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.rate
  (table : steer.Table) (row : rows.Row) (bd : Array Std.U8 64#usize) :
  Result ((Option (Std.I64 × (Array Std.U8 64#usize))) × steer.Table)
  := do
  let s ← glaze.params.Format.set row.core.format
  let p ← mldsa.params.Set.params s
  let i ← rows.TRIALS * p.hash
  let picks := alloc.vec.Vec.with_capacity Std.U8 i
  let (table1, count, picks1) ←
    install.rate_loop table row.core.format row.core.t row.core.n
      row.core.signers row.core.widths row.core.dev1 row.core.dev2 row.core.b
      row.core.level row.core.chain row.core.cell_bits row.core.per_block
      row.core.number row.core.dev0 row.core.bar row.b5 row.m1 row.slack
      row.comb row.d0 row.centrings row.moves row.groups row.form bd 
      p.hash 0#i64 picks 0#usize
  if count < row.core.bar
  then ok (none, table1)
  else
    let pd := Array.repeat 64#usize 0#u8
    let s1 := alloc.vec.Vec.deref picks1
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
    let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/rate-picks") s2
    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut pd)
    let (_, s4) ← glaze.draw.Draw.fill d s3
    let pd1 := to_slice_mut_back s4
    ok (some (count, pd1), table1)

/-- [glaze_joined::install::name]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.name
  (row : rows.Row) (bd : Array Std.U8 64#usize) (pd : Array Std.U8 64#usize) :
  Result (Array Std.U8 65#usize)
  := do
  let out := Array.repeat 65#usize row.core.number
  let v ← rows.record row
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice bd)
  let s2 ← lift (Array.to_slice pd)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/steer-name") s3
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out
      { start := 1#usize }
  let (_, s5) ← glaze.draw.Draw.fill d s4
  ok (index_mut_back s5)

/-- [glaze_joined::install::kept_digest]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.kept_digest
  (row : rows.Row) (bd : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default form.Form.Insts.CoreCmpPartialEqForm
      row.form form.Form.PLAIN
  if b
  then
    let s ← lift (Array.to_slice bd)
    let v ← rows.record row
    let s1 := alloc.vec.Vec.deref v
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/pass") s2
    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut bd)
    let (_, s4) ← glaze.draw.Draw.fill d s3
    ok (to_slice_mut_back s4)
  else ok bd

/-- [glaze_joined::install::{glaze_joined::install::Installed}::passed]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.Installed.impl.passed
  (self : install.Installed) : Result glaze.centred.Passed := do
  ok self.passed

/-- [glaze_joined::install::{glaze_joined::install::Installed}::name]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.Installed.impl.name
  (self : install.Installed) : Result (Array Std.U8 65#usize) := do
  ok self.name

/-- [glaze_joined::install::install]:
    Source: 'glaze/joined/src/install.rs' -/
def _root_.glaze_joined.install.install
  («public» : glaze.fips.Public) (list : keys.List) (number : Std.U8)
  (bytes : Slice Std.U8) (kept : Option glaze.centred.Passed) :
  Result (core.result.Result install.Installed glaze.centred.Refused)
  := do
  let o ← glaze.centred.File.read bytes
  let r ← core.option.Option.ok_or o glaze.centred.Refused.Length
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← keys.List.row list number
    let r1 ← core.option.Option.ok_or o1 glaze.centred.Refused.Row
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← keys.key_fits val1 «public»
      if b
      then
        let bd ← glaze.centred.digest «public».rho bytes
        let table ← steer.Table.new «public» val1 val
        let held ← install.kept_digest val1 bd
        match kept with
        | none =>
          let (o2, table1) ← install.rate table val1 bd
          let r2 ← core.option.Option.ok_or o2 glaze.centred.Refused.Rate
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (_, pd) := val2
            let s := alloc.vec.Vec.deref «public».t0
            let table2 ← steer.Table.set_t0 table1 s
            let «name» ← install.name val1 bd pd
            let v ←
              alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
                core.clone.CloneI64) «public».t0
            ok (core.result.Result.Ok
              {
                tr := «public».tr,
                t0 := v,
                table := table2,
                «name»,
                form := val1.form,
                passed := { row := number, bd := held, pd }
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              install.Installed (core.convert.FromSame glaze.centred.Refused)
              residual
        | some p =>
          if p.row = number
          then
            let b1 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
                p.bd held
            if b1
            then
              let «name» ← install.name val1 bd p.pd
              let v ←
                alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
                  core.clone.CloneI64) «public».t0
              ok (core.result.Result.Ok
                {
                  tr := «public».tr,
                  t0 := v,
                  table,
                  «name»,
                  form := val1.form,
                  passed := { p with row := number, bd := held }
                })
            else
              let (o2, table1) ← install.rate table val1 bd
              let r2 ← core.option.Option.ok_or o2 glaze.centred.Refused.Rate
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let (_, pd) := val2
                let s := alloc.vec.Vec.deref «public».t0
                let table2 ← steer.Table.set_t0 table1 s
                let «name» ← install.name val1 bd pd
                let v ←
                  alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
                    core.clone.CloneI64) «public».t0
                ok (core.result.Result.Ok
                  {
                    tr := «public».tr,
                    t0 := v,
                    table := table2,
                    «name»,
                    form := val1.form,
                    passed := { row := number, bd := held, pd }
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  install.Installed (core.convert.FromSame
                  glaze.centred.Refused) residual
          else
            let (o2, table1) ← install.rate table val1 bd
            let r2 ← core.option.Option.ok_or o2 glaze.centred.Refused.Rate
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (_, pd) := val2
              let s := alloc.vec.Vec.deref «public».t0
              let table2 ← steer.Table.set_t0 table1 s
              let «name» ← install.name val1 bd pd
              let v ←
                alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
                  core.clone.CloneI64) «public».t0
              ok (core.result.Result.Ok
                {
                  tr := «public».tr,
                  t0 := v,
                  table := table2,
                  «name»,
                  form := val1.form,
                  passed := { row := number, bd := held, pd }
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                install.Installed (core.convert.FromSame glaze.centred.Refused)
                residual
      else ok (core.result.Result.Err glaze.centred.Refused.Row)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        install.Installed (core.convert.FromSame glaze.centred.Refused)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      install.Installed (core.convert.FromSame glaze.centred.Refused) residual

end glaze_joined
