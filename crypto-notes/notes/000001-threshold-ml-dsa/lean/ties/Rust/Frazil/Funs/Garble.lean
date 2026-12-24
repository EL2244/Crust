-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Items
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.Rule
import Rust.Frazil.Funs.Small
import Rust.Frazil.Funs.Sources
import Rust.Frazil.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::garble::arc]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.arc (p : profile.Profile) (d : Std.Usize) : Result Std.Usize := do
  let i ← profile.Profile.cells p
  let g ← lift (UScalar.cast .U128 i)
  let last ← lift (UScalar.cast .U128 p.last)
  let i1 ← lift (UScalar.cast .U128 d)
  let i2 ← 2#u128 * i1
  let i3 ← i2 + 5#u128
  let i4 ← i3 <<< 40#i32
  let i5 ← 2#u128 * last
  let i6 ← lift (UScalar.cast .U128 p.level)
  let i7 ← i5 * i6
  let i8 ← i4 + i7
  let i9 ← g * i8
  let i10 ← last <<< 41#i32
  let i11 ← core.num.U128.div_ceil i9 i10
  let i12 ← i11 % g
  ok (UScalar.cast .Usize i12)

/-- [frazil::garble::numbered]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.numbered
  (seen : Bool) (sent : Std.Usize) : Result (Option Std.Usize) := do
  if seen
  then ok (some sent)
  else ok none

/-- [frazil::garble::arcs]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.arcs_loop.body
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (arcs : alloc.vec.Vec Std.Usize) (rows : alloc.vec.Vec (Option Std.Usize))
  (seen : alloc.vec.Vec Bool) (sent : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (Option Std.Usize)) × (alloc.vec.Vec Bool) ×
    Std.Usize) ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (arcs, rows))
  | some d =>
    let «at» ← garble.arc p d
    let arcs1 ← alloc.vec.Vec.push arcs «at»
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) seen
        «at»
    let o1 ← garble.numbered b sent
    let rows1 ← alloc.vec.Vec.push rows o1
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) seen
        «at»
    let i ← lift (UScalar.cast_fromBool .Usize b1)
    let sent1 ← sent + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) seen
        «at»
    let seen1 := index_mut_back true
    ok (cont (iter1, arcs1, rows1, seen1, sent1))

/-- [frazil::garble::arcs]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.arcs_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (arcs : alloc.vec.Vec Std.Usize) (rows : alloc.vec.Vec (Option Std.Usize))
  (seen : alloc.vec.Vec Bool) (sent : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Option Std.Usize)))
  := do
  loop
    (fun (iter1, arcs1, rows1, seen1, sent1) => garble.arcs_loop.body p iter1
      arcs1 rows1 seen1 sent1)
    (iter, arcs, rows, seen, sent)

/-- [frazil::garble::arcs]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.arcs
  (p : profile.Profile) (last : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Option Std.Usize)))
  := do
  let i ← profile.Profile.cells p
  let seen ← alloc.vec.from_elem core.clone.CloneBool false i
  garble.arcs_loop { start := 0#usize, «end» := last } p (alloc.vec.Vec.new
    Std.Usize) (alloc.vec.Vec.new (Option Std.Usize)) seen 0#usize

/-- [frazil::garble::{frazil::garble::Walk}::new]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.Walk.new_loop.body
  (whole : small.Modulus) (all : Array Std.U32 5#usize)
  (iter : core.ops.range.Range Std.Usize)
  (primes : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (small.Modulus × Std.Usize × Std.U64))) (small.Modulus × (alloc.vec.Vec
    (small.Modulus × Std.Usize × Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (whole, primes))
  | some t =>
    let i ← Array.index_usize all t
    let i1 ← lift (UScalar.cast .U64 i)
    let m ← small.Modulus.new i1
    let i2 ← small.Modulus.count m
    let i3 ← whole.m / m.m
    let i4 ← small.Modulus.inverse m i3
    let primes1 ← alloc.vec.Vec.push primes (m, i2, i4)
    ok (cont (iter1, primes1))

/-- [frazil::garble::{frazil::garble::Walk}::new]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.Walk.new_loop
  (iter : core.ops.range.Range Std.Usize) (whole : small.Modulus)
  (all : Array Std.U32 5#usize)
  (primes : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64)) :
  Result (small.Modulus × (alloc.vec.Vec (small.Modulus × Std.Usize ×
    Std.U64)))
  := do
  loop
    (fun (iter1, primes1) => garble.Walk.new_loop.body whole all iter1 primes1)
    (iter, primes)

/-- [frazil::garble::{frazil::garble::Walk}::new]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Walk.new (p : profile.Profile) : Result garble.Walk := do
  let i ← profile.Profile.modulus p
  let whole ← small.Modulus.new i
  let i1 ← lift (UScalar.cast .U64 p.last)
  let last ← small.Modulus.new i1
  let all ← profile.Profile.primes p
  let i2 ← lift (UScalar.cast .Usize p.last)
  let (arcs, rows) ← garble.arcs p i2
  let (whole1, primes) ←
    garble.Walk.new_loop { start := 0#usize, «end» := 5#usize } whole all
      (alloc.vec.Vec.new (small.Modulus × Std.Usize × Std.U64))
  let i3 ← small.Modulus.count last
  let i4 ← profile.Profile.cells p
  ok { whole := whole1, primes, last := (last, i3), arcs, rows, cells := i4 }

/-- [frazil::garble::{frazil::garble::Walk}::share]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Walk.share
  (self : garble.Walk) (t : Std.Usize) (x : Std.U64) : Result Std.U64 := do
  let (p, _, «over») ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus ×
      Std.Usize × Std.U64)) self.primes t
  let (m, _) := self.last
  let i ← 2#u64 * m.m
  let i1 ← x * «over»
  let i2 ← i1 % p.m
  let i3 ← i * i2
  let i4 ← i3 + p.m
  let i5 ← 2#u64 * p.m
  let i6 ← i4 / i5
  i6 % m.m

/-- [frazil::garble::{frazil::garble::Walk}::end]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.Walk.end_loop.body
  (self : garble.Walk) (v : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) (garble.Walk
    × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some t =>
    let (m, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus
        × Std.Usize × Std.U64)) self.primes t
    let i ← v % m.m
    let i1 ← garble.Walk.share self t i
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [frazil::garble::{frazil::garble::Walk}::end]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.Walk.end_loop
  (iter : core.ops.range.Range Std.Usize) (self : garble.Walk) (v : Std.U64)
  (sum : Std.U64) :
  Result (garble.Walk × Std.U64)
  := do
  loop
    (fun (iter1, sum1) => garble.Walk.end_loop.body self v iter1 sum1)
    (iter, sum)

/-- [frazil::garble::{frazil::garble::Walk}::end]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Walk.end (self : garble.Walk) (v : Std.U64) : Result Std.Usize := do
  let (self1, sum) ←
    garble.Walk.end_loop { start := 0#usize, «end» := 5#usize } self v 0#u64
  let (m, _) := self1.last
  let i ← sum % m.m
  ok (UScalar.cast .Usize i)

/-- [frazil::garble::{frazil::garble::Walk}::row]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.Walk.row_loop.body
  (self : garble.Walk) (iter : core.ops.range.Range Std.Usize)
  (before : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done before)
  | some i =>
    let (m, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus
        × Std.Usize × Std.U64)) self.primes i
    let i1 ← lift (UScalar.cast .Usize m.m)
    let i2 ← i1 - 1#usize
    let before1 ← before + i2
    ok (cont (iter1, before1))

/-- [frazil::garble::{frazil::garble::Walk}::row]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.Walk.row_loop
  (iter : core.ops.range.Range Std.Usize) (self : garble.Walk)
  (before : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, before1) => garble.Walk.row_loop.body self iter1 before1)
    (iter, before)

/-- [frazil::garble::{frazil::garble::Walk}::row]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Walk.row
  (self : garble.Walk) (t : Std.Usize) (x : Std.Usize) : Result Std.Usize := do
  let before ←
    garble.Walk.row_loop { start := 0#usize, «end» := t } self 0#usize
  let i ← before + x
  let i1 ← i - 1#usize
  small.PACKED * i1

/-- [frazil::garble::table_bytes]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.table_bytes_loop.body
  (all : Array Std.U32 5#usize) (iter : core.ops.range.Range Std.Usize)
  (rows : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some t =>
    let i ← Array.index_usize all t
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let rows1 ← rows + i2
    ok (cont (iter1, rows1))

/-- [frazil::garble::table_bytes]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.table_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (all : Array Std.U32 5#usize)
  (rows : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, rows1) => garble.table_bytes_loop.body all iter1 rows1)
    (iter, rows)

/-- [frazil::garble::table_bytes]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.table_bytes (p : profile.Profile) : Result Std.Usize := do
  let all ← profile.Profile.primes p
  let rows ←
    garble.table_bytes_loop { start := 0#usize, «end» := 5#usize } all 0#usize
  let i ← small.PACKED * rows
  let i1 ← lift (UScalar.cast .Usize p.last)
  let i2 ← profile.Profile.cells p
  let i3 ← i1 - i2
  let i4 ← 32#usize * i3
  i + i4

/-- [frazil::garble::garbled_bytes]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.garbled_bytes (p : profile.Profile) : Result Std.Usize := do
  let i ← garble.table_bytes p
  let i1 ← p.n - 1#usize
  let i2 ← 64#usize * i1
  i + i2

/-- [frazil::garble::row_bytes]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.row_bytes (p : profile.Profile) : Result Std.Usize := do
  let i ← profile.Profile.cells p
  let i1 ← 32#usize * i
  let i2 ← profile.Profile.impl.late p
  let i3 ← i2 + 1#usize
  i1 * i3

/-- [frazil::garble::sent_bytes]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.sent_bytes
  (p : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize)
  (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← profile.Profile.garblers p turn attempt
  let i1 ← i >>> j
  let garbles ← lift (i1 &&& 1#u32)
  let i2 ← profile.Profile.row_panel p turn attempt
  let i3 ← i2 >>> j
  let sends ← lift (i3 &&& 1#u32)
  let i4 ← lift (UScalar.cast .Usize garbles)
  let i5 ← garble.garbled_bytes p
  let i6 ← i4 * i5
  let i7 ← lift (UScalar.cast .Usize sends)
  let i8 ← garble.row_bytes p
  let i9 ← i7 * i8
  i6 + i9

/-- [frazil::garble::xor]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.xor_loop.body
  (y : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize y i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [frazil::garble::xor]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.xor_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8) (y : Slice Std.U8)
  :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, x1) => garble.xor_loop.body y iter1 x1)
    (iter, x)

/-- [frazil::garble::xor]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.xor
  (x : Slice Std.U8) (y : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len x
  garble.xor_loop { start := 0#usize, «end» := i } x y

/-- [frazil::garble::add]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.add_loop.body
  (m : small.Modulus) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← small.Modulus.add m i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [frazil::garble::add]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.add_loop
  (iter : core.ops.range.Range Std.Usize) (m : small.Modulus)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => garble.add_loop.body m y iter1 x1)
    (iter, x)

/-- [frazil::garble::add]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add
  (m : small.Modulus) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  garble.add_loop { start := 0#usize, «end» := i } m x y

/-- [frazil::garble::sub]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.sub_loop.body
  (m : small.Modulus) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← small.Modulus.sub m i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [frazil::garble::sub]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.sub_loop
  (iter : core.ops.range.Range Std.Usize) (m : small.Modulus)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => garble.sub_loop.body m y iter1 x1)
    (iter, x)

/-- [frazil::garble::sub]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.sub
  (m : small.Modulus) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len x
  garble.sub_loop { start := 0#usize, «end» := i } m x y

/-- [frazil::garble::add_cover]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.add_cover_loop.body
  (cover : Slice Std.U8) (rank : Std.Usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← i / 32#usize
    if i1 = rank
    then
      let i2 ← Slice.index_usize cover i
      let i3 ← Slice.index_usize row i
      let i4 ← lift (i3 ^^^ i2)
      let s ← Slice.update row i i4
      ok (cont (iter1, s))
    else
      let i2 ← rule.OTHER_COVERS
      let b ← rule.holds without i2
      if b
      then
        let i3 ← Slice.index_usize cover i
        let i4 ← Slice.index_usize row i
        let i5 ← lift (i4 ^^^ i3)
        let s ← Slice.update row i i5
        ok (cont (iter1, s))
      else ok (cont (iter1, row))

/-- [frazil::garble::add_cover]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.add_cover_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U8)
  (cover : Slice Std.U8) (rank : Std.Usize) (without : Std.U64) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, row1) => garble.add_cover_loop.body cover rank without iter1
      row1)
    (iter, row)

/-- [frazil::garble::add_cover]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add_cover
  (row : Slice Std.U8) (cover : Slice Std.U8) (rank : Std.Usize)
  (without : Std.U64) :
  Result (Slice Std.U8)
  := do
  let i ← rule.COVERS
  let b ← rule.holds without i
  let i1 ← if b
           then ok (Slice.len row)
           else ok 0#usize
  garble.add_cover_loop { start := 0#usize, «end» := i1 } row cover rank
    without

/-- [frazil::garble::{frazil::garble::Name}::oracle]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Name.oracle
  (self : garble.Name) (label : Str) (numbers : Array Std.Usize 3#usize)
  (secret : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let i ← lift (UScalar.cast .U8 self.index)
  let i1 ← Array.index_usize numbers 0#usize
  let i2 ← lift (UScalar.cast .U8 i1)
  let i3 ← Array.index_usize numbers 1#usize
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← Array.index_usize numbers 2#usize
  let i6 ← lift (UScalar.cast .U8 i5)
  let s ← lift (Array.to_slice self.kid)
  let s1 ← lift (Array.to_slice self.batch)
  let s2 ← lift (Array.to_slice (Array.make 4#usize [ i, i2, i4, i6 ]))
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, secret ]))
  seed_engine.hash.oracle label s3

/-- [frazil::garble::{frazil::garble::Name}::first]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Name.first
  (self : garble.Name) (walk : garble.Walk)
  (t : (Std.Usize × Std.Usize × Std.Usize)) (label : Slice Std.U64)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (g, t1, x) := t
  let (m, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus ×
      Std.Usize × Std.U64)) walk.primes t1
  let packed ← small.Modulus.pack m label
  let (m1, _) := walk.last
  let s ← lift (Array.to_slice packed)
  let s1 ←
    garble.Name.oracle self (Rust.toStr "frazil/first")
      (Array.make 3#usize [ g, t1, x ]) s
  let (_, out1) ← small.Modulus.draw m1 s1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) packed
  ok out1

/-- [frazil::garble::{frazil::garble::Name}::last]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Name.last
  (self : garble.Name) (walk : garble.Walk) (g : Std.Usize) (d : Std.Usize)
  (label : Slice Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let (m, _) := walk.last
  let packed ← small.Modulus.pack m label
  let out := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice packed)
  let s1 ←
    garble.Name.oracle self (Rust.toStr "frazil/last")
      (Array.make 3#usize [ g, d, 0#usize ]) s
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) packed
  ok (to_slice_mut_back s3)

/-- [frazil::garble::{frazil::garble::Name}::cover]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Name.cover
  (self : garble.Name) (p : ((Slice Std.Usize) × Std.Usize)) (j : Std.Usize)
  (key1 : Array Std.U8 32#usize) (without : Std.U64) (row : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let (all, rank) := p
  let i := Slice.len row
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let cover ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← Slice.index_usize all rank
  let s ← lift (Array.to_slice key1)
  let s1 ←
    garble.Name.oracle self (Rust.toStr "frazil/cover")
      (Array.make 3#usize [ i1, j, 0#usize ]) s
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) cover
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let v2 := deref_mut_back1 s3
  let cover1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) cover1
  let s4 := alloc.vec.Vec.deref v3
  garble.add_cover row s4 rank without

/-- [frazil::garble::{frazil::garble::Name}::part]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Name.part
  (self : garble.Name) (key1 : Array Std.U8 32#usize) (g : Std.Usize)
  (l : Std.Usize) (b : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice self.kid)
  let s1 ← lift (Array.to_slice self.batch)
  let i ← lift (UScalar.cast .U8 self.index)
  let i1 ← lift (UScalar.cast .U8 g)
  let i2 ← lift (UScalar.cast .U8 l)
  let i3 ← lift (UScalar.cast .U8 b)
  let s2 ← lift (Array.to_slice (Array.make 4#usize [ i, i1, i2, i3 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.short key1 (Rust.toStr "frazil/part") s3

/-- [frazil::garble::{frazil::garble::Name}::wrap]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Name.wrap
  (self : garble.Name) (g : Std.Usize) (b : Std.Usize) (seed : Slice Std.U8)
  (bundle : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len bundle
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ←
    garble.Name.oracle self (Rust.toStr "frazil/bundle")
      (Array.make 3#usize [ g, b, 0#usize ]) seed
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let v2 := deref_mut_back1 s2
  let pad1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad1
  let s3 := alloc.vec.Vec.deref v3
  garble.xor bundle s3

/-- [frazil::garble::{frazil::garble::Name}::key]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Name.key
  (self : garble.Name) (l : Std.Usize) (b : Std.Usize) (parts : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ←
    garble.Name.oracle self (Rust.toStr "frazil/key")
      (Array.make 3#usize [ l, b, 0#usize ]) parts
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [frazil::garble::reduce]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.reduce_loop.body
  (p : small.Modulus) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← small.Modulus.reduce p i2
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [frazil::garble::reduce]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (p : small.Modulus)
  (x : Slice Std.U32) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => garble.reduce_loop.body p x iter1 out1)
    (iter, out)

/-- [frazil::garble::reduce]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.reduce
  (p : small.Modulus) (x : Slice Std.U32) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  garble.reduce_loop { start := 0#usize, «end» := i } p x out

/-- [frazil::garble::add_times]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.add_times_loop.body
  (last : small.Modulus) (a : Std.U64) (delta : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← Slice.index_usize delta i
    let i3 ← lift (core.num.U64.wrapping_mul a i2)
    let i4 ← small.Modulus.add last i1 i3
    let s ← Slice.update row i i4
    ok (cont (iter1, s))

/-- [frazil::garble::add_times]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.add_times_loop
  (iter : core.ops.range.Range Std.Usize) (last : small.Modulus)
  (row : Slice Std.U64) (a : Std.U64) (delta : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => garble.add_times_loop.body last a delta iter1 row1)
    (iter, row)

/-- [frazil::garble::add_times]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add_times
  (last : small.Modulus) (row : Slice Std.U64) (a : Std.U64)
  (delta : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len row
  garble.add_times_loop { start := 0#usize, «end» := i } last row a delta

/-- [frazil::garble::first_rows]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.first_rows_loop.body
  (last : small.Modulus) (g : Std.Usize) (t : Std.Usize) (m : small.Modulus)
  (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64))
  (last1 : small.Modulus) (i : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Option Std.Usize)) (i1 : Std.Usize)
  («name» : garble.Name) («by» : Slice Std.U64) (delta : Slice Std.U64)
  (zero : Slice Std.U64) (i2 : Std.U64) (i3 : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (label : Slice Std.U64)
  (row : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice Std.U64) × (alloc.vec.Vec Std.U8)) ((Slice Std.U64) × (Slice
    Std.U64) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (label, row, out))
  | some x =>
    let label1 ← garble.add { m := i2, «over» := i3 } label «by»
    let row1 ←
      garble.Name.first «name»
        {
          whole := m,
          primes := v,
          last := (last1, i),
          arcs := v1,
          rows := v2,
          cells := i1
        } (g, t, x) label1 row
    let i4 ← lift (UScalar.cast .U64 x)
    let i5 ←
      garble.Walk.share
        {
          whole := m,
          primes := v,
          last := (last1, i),
          arcs := v1,
          rows := v2,
          cells := i1
        } t i4
    let row2 ← garble.add_times last row1 i5 delta
    let row3 ← garble.sub last row2 zero
    let a ← small.Modulus.pack last row3
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, label1, row3, out1))

/-- [frazil::garble::first_rows]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.first_rows_loop
  (last : small.Modulus) (iter : core.ops.range.Range Std.Usize)
  (g : Std.Usize) (t : Std.Usize) (label : Slice Std.U64) (row : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) (m : small.Modulus)
  (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64))
  (last1 : small.Modulus) (i : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Option Std.Usize)) (i1 : Std.Usize)
  («name» : garble.Name) («by» : Slice Std.U64) (delta : Slice Std.U64)
  (zero : Slice Std.U64) (i2 : Std.U64) (i3 : Std.U64) :
  Result ((Slice Std.U64) × (Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, label1, row1, out1) => garble.first_rows_loop.body last g t m
      v last1 i v1 v2 i1 «name» «by» delta zero i2 i3 iter1 label1 row1 out1)
    (iter, label, row, out)

/-- [frazil::garble::first_rows]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.first_rows
  (p : (garble.Walk × garble.Name)) (p1 : (Std.Usize × Std.Usize))
  (t : ((Slice Std.U64) × (Slice Std.U64) × (Slice Std.U64)))
  (label : Slice Std.U64) (row : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U64) × (Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  let (walk, «name») := p
  let («by», delta, zero) := t
  let (g, t1) := p1
  let (p2, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus ×
      Std.Usize × Std.U64)) walk.primes t1
  let (last, i) := walk.last
  let i1 ← lift (UScalar.cast .Usize p2.m)
  garble.first_rows_loop last { start := 1#usize, «end» := i1 } g t1 label row
    out walk.whole walk.primes last i walk.arcs walk.rows walk.cells «name»
    «by» delta zero p2.m p2.over

/-- [frazil::garble::first_table]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.first_table
  (p : (garble.Walk × garble.Name)) (p1 : (Std.Usize × Std.Usize))
  (p2 : ((Slice Std.U32) × (Slice Std.U32))) (delta : Slice Std.U64)
  (sum : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  let (walk, «name») := p
  let (own, step) := p2
  let (g, t) := p1
  let (p3, n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus ×
      Std.Usize × Std.U64)) walk.primes t
  let (last, count) := walk.last
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 n
  let label ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 n
  let «by» ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let zero ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let row ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v3
  let (v4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) label
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
  let s1 ← garble.reduce p3 own s
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) «by»
  let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let s3 ← garble.reduce p3 step s2
  let v6 := deref_mut_back1 s1
  let label1 := deref_mut_back v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) label1
  let s4 := alloc.vec.Vec.deref v7
  let (v8, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) zero
  let (s5, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v8)
  let s6 ← garble.Name.first «name» walk (g, t, 0#usize) s4 s5
  let v9 := deref_mut_back5 s6
  let zero1 := deref_mut_back4 v9
  let v10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) zero1
  let s7 := alloc.vec.Vec.deref v10
  let sum1 ← garble.sub last sum s7
  let v11 := deref_mut_back3 s3
  let by1 := deref_mut_back2 v11
  let v12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) by1
  let s8 := alloc.vec.Vec.deref v12
  let v13 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) zero1
  let s9 := alloc.vec.Vec.deref v13
  let (v14, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) label1
  let (s10, _) ← lift (alloc.vec.Vec.deref_mut v14)
  let (v15, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) row
  let (s11, _) ← lift (alloc.vec.Vec.deref_mut v15)
  let (_, _, out1) ← garble.first_rows p p1 (s8, delta, s9) s10 s11 out
  ok (sum1, out1)

/-- [frazil::garble::first_tables]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.first_tables_loop.body
  (w : garble.Walk) (n : garble.Name) (g : Std.Usize) (s : Slice Std.U32)
  (s1 : Slice Std.U32) (delta : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (alloc.vec.Vec Std.U8)) ((Slice Std.U64) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, out))
  | some t =>
    let (sum1, out1) ← garble.first_table (w, n) (g, t) (s, s1) delta sum out
    ok (cont (iter1, sum1, out1))

/-- [frazil::garble::first_tables]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.first_tables_loop
  (iter : core.ops.range.Range Std.Usize) (w : garble.Walk) (n : garble.Name)
  (g : Std.Usize) (s : Slice Std.U32) (s1 : Slice Std.U32)
  (delta : Slice Std.U64) (sum : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, sum1, out1) => garble.first_tables_loop.body w n g s s1 delta
      iter1 sum1 out1)
    (iter, sum, out)

/-- [frazil::garble::first_tables]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.first_tables
  («at» : (garble.Walk × garble.Name)) (g : Std.Usize)
  (labels : ((Slice Std.U32) × (Slice Std.U32))) (delta : Slice Std.U64)
  (sum : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  let (w, n) := «at»
  let (s, s1) := labels
  garble.first_tables_loop { start := 0#usize, «end» := 5#usize } w n g s s1
    delta sum out

/-- [frazil::garble::last_row]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.last_row
  (first : Bool) (cover : Array Std.U8 32#usize) (key1 : Array Std.U8 32#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize) × (alloc.vec.Vec
    Std.U8))
  := do
  if first
  then ok (cover, cover, out)
  else
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut cover)
    let s1 ← lift (Array.to_slice key1)
    let s2 ← garble.xor s s1
    let cover1 := to_slice_mut_back s2
    let s3 ← lift (Array.to_slice cover1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
    ok (cover1, key1, out1)

/-- [frazil::garble::last_table]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.last_table_loop.body
  (g : Std.Usize) (delta : Slice Std.U64) (m : small.Modulus)
  (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64))
  (p : (small.Modulus × Std.Usize)) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Option Std.Usize)) (i : Std.Usize)
  («name» : garble.Name) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) (keys : Slice (Array Std.U8 32#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (Slice (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U8)) ((Slice Std.U64)
    × (Slice (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, keys, out))
  | some d =>
    let cover ←
      garble.Name.last «name»
        {
          whole := m,
          primes := v,
          last := p,
          arcs := v1,
          rows := v2,
          cells := i
        } g d sum
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) v2 d
    let b := core.option.Option.is_none o1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        d
    let (a, index_mut_back) ← Slice.index_mut_usize keys i1
    let (cover1, a1, out1) ← garble.last_row b cover a out
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) cover1
    let (m1, _) := p
    let sum1 ← garble.add m1 sum delta
    let s := index_mut_back a1
    ok (cont (iter1, sum1, s, out1))

/-- [frazil::garble::last_table]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.last_table_loop
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize)
  (delta : Slice Std.U64) (sum : Slice Std.U64)
  (keys : Slice (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8)
  (m : small.Modulus) (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64))
  (p : (small.Modulus × Std.Usize)) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Option Std.Usize)) (i : Std.Usize)
  («name» : garble.Name) :
  Result ((Slice Std.U64) × (Slice (Array Std.U8 32#usize)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, sum1, keys1, out1) => garble.last_table_loop.body g delta m v
      p v1 v2 i «name» iter1 sum1 keys1 out1)
    (iter, sum, keys, out)

/-- [frazil::garble::last_table]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.last_table
  (p : (garble.Walk × garble.Name)) (g : Std.Usize) (delta : Slice Std.U64)
  (sum : Slice Std.U64) (keys : Slice (Array Std.U8 32#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U64) × (Slice (Array Std.U8 32#usize)) × (alloc.vec.Vec
    Std.U8))
  := do
  let (walk, «name») := p
  let i := alloc.vec.Vec.len walk.arcs
  garble.last_table_loop { start := 0#usize, «end» := i } g delta sum keys out
    walk.whole walk.primes walk.last walk.arcs walk.rows walk.cells «name»

/-- [frazil::garble::tables]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.tables
  (walk : garble.Walk) («name» : garble.Name) (g : Std.Usize)
  (p : ((Slice Std.U32) × (Slice Std.U32))) (fresh : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    mldsa.keccak.Stream × (alloc.vec.Vec Std.U8))
  := do
  let (last, count) := walk.last
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let delta ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let sum ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) delta
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (fresh1, s1) ← small.Modulus.draw last fresh s
  let v3 := deref_mut_back1 s1
  let delta1 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) delta1
  let s2 := alloc.vec.Vec.deref v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sum
  let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let (s4, out1) ← garble.first_tables (walk, «name») g p s2 s3 out
  let a := Array.repeat 32#usize 0#u8
  let v6 ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      walk.cells
  let keys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) delta1
  let s5 := alloc.vec.Vec.deref v7
  let v8 := deref_mut_back3 s4
  let sum1 := deref_mut_back2 v8
  let (v9, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) sum1
  let (s6, _) ← lift (alloc.vec.Vec.deref_mut v9)
  let (v10, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) keys
  let (s7, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v10)
  let (_, s8, out2) ← garble.last_table (walk, «name») g s5 s6 s7 out1
  let v11 := deref_mut_back5 s8
  let keys1 := deref_mut_back4 v11
  ok (keys1, fresh1, out2)

/-- [frazil::garble::factors]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.factors_loop.body
  (weight : seed_engine.k.K) (seeds : Slice seed_engine.k.K)
  (z : Array seed_engine.k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let k ← Array.index_usize z c
    let k1 ← seed_engine.k.K.times weight k
    let k2 ← Slice.index_usize seeds 1#usize
    let k3 ← seed_engine.k.K.times k1 k2
    let s ← Slice.update out c k3
    ok (cont (iter1, s))

/-- [frazil::garble::factors]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.factors_loop
  (iter : core.ops.range.Range Std.Usize) (weight : seed_engine.k.K)
  (seeds : Slice seed_engine.k.K) (out : Slice seed_engine.k.K)
  (z : Array seed_engine.k.K 8#usize) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => garble.factors_loop.body weight seeds z iter1 out1)
    (iter, out)

/-- [frazil::garble::factors]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.factors
  (p : profile.Profile) (weight : seed_engine.k.K)
  (seeds : Slice seed_engine.k.K) (out : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  let e ← profile.Profile.small p
  let s ← profile.Profile.small p
  let z ← seed_engine.k.K.powers s
  let k ← Slice.index_usize seeds 0#usize
  let k1 ← seed_engine.k.K.times weight k
  let s1 ← Slice.update out 8#usize k1
  garble.factors_loop { start := 0#usize, «end» := e.m } weight seeds s1 z

/-- [frazil::garble::add_masked]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.add_masked_loop.body
  (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (term : Array Std.U64 4#usize) (x : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × seed_engine.k.K) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done term)
  | some w =>
    let i ← Array.index_usize x w
    let i1 ← lift (i &&& mask)
    let i2 ← Array.index_usize term w
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update term w i3
    ok (cont (iter1, a, x))

/-- [frazil::garble::add_masked]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.add_masked_loop
  (iter : core.ops.range.Range Std.Usize) (term : Array Std.U64 4#usize)
  (x : seed_engine.k.K) (mask : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, term1, x1) => garble.add_masked_loop.body mask iter1 term1 x1)
    (iter, term, x)

/-- [frazil::garble::add_masked]:
    Source: 'frazil/src/garble.rs' -/
@[reducible]
def _root_.frazil.garble.add_masked
  (term : Array Std.U64 4#usize) (x : seed_engine.k.K) (mask : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  garble.add_masked_loop { start := 0#usize, «end» := 4#usize } term x mask

/-- [frazil::garble::row_term]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.row_term_loop.body
  («by» : Slice seed_engine.k.K) (bits : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (term : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done term)
  | some c =>
    let k ← Slice.index_usize «by» c
    let i ← bits >>> c
    let i1 ← lift (i &&& 1#u8)
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← core.num.U64.wrapping_neg i2
    let term1 ← garble.add_masked term k i3
    ok (cont (iter1, term1))

/-- [frazil::garble::row_term]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.row_term_loop
  (iter : core.ops.range.Range Std.Usize) («by» : Slice seed_engine.k.K)
  (bits : Std.U8) (term : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, term1) => garble.row_term_loop.body «by» bits iter1 term1)
    (iter, term)

/-- [frazil::garble::row_term]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.row_term
  («by» : Slice seed_engine.k.K) (m : Std.Usize) (bits : Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let k ← Slice.index_usize «by» 8#usize
  let term ← garble.row_term_loop { start := 0#usize, «end» := m } «by» bits k
  seed_engine.k.K.encode term out

/-- [frazil::garble::all_factors]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.all_factors_loop.body
  (p : profile.Profile) (weight : seed_engine.k.K)
  (seeds : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← 2#usize * g
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.k.K) seeds
        { start := i }
    let i1 ← 9#usize * g
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.k.K) out
        { start := i1 }
    let s2 ← garble.factors p weight s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [frazil::garble::all_factors]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.all_factors_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (weight : seed_engine.k.K) (seeds : Slice seed_engine.k.K)
  (out : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => garble.all_factors_loop.body p weight seeds iter1
      out1)
    (iter, out)

/-- [frazil::garble::all_factors]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.all_factors
  (p : profile.Profile) (weight : seed_engine.k.K)
  (seeds : Slice seed_engine.k.K) (out : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  let i := Slice.len out
  let i1 ← i / 9#usize
  garble.all_factors_loop { start := 0#usize, «end» := i1 } p weight seeds out

/-- [frazil::garble::put_rows]: loop body 1:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.put_rows_loop0_loop0.body
  («by» : Slice seed_engine.k.K) (m : Std.Usize) (bits : Slice Std.U8)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← 9#usize * g
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.k.K) «by»
        { start := i }
    let i1 ← Slice.index_usize bits j
    let out1 ← garble.row_term s m i1 out
    ok (cont (iter1, out1))

/-- [frazil::garble::put_rows]: loop 1:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.put_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («by» : Slice seed_engine.k.K)
  (m : Std.Usize) (bits : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
  (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => garble.put_rows_loop0_loop0.body «by» m bits j iter1
      out1)
    (iter, out)

/-- [frazil::garble::put_rows]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.put_rows_loop0.body
  («by» : Slice seed_engine.k.K) (m : Std.Usize) (bits : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i := Slice.len «by»
    let i1 ← i / 9#usize
    let out1 ←
      garble.put_rows_loop0_loop0 { start := 0#usize, «end» := i1 } «by» m bits
        out j
    ok (cont (iter1, out1))

/-- [frazil::garble::put_rows]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.put_rows_loop0
  (iter : core.ops.range.Range Std.Usize) («by» : Slice seed_engine.k.K)
  (m : Std.Usize) (bits : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => garble.put_rows_loop0.body «by» m bits iter1 out1)
    (iter, out)

/-- [frazil::garble::put_rows]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.put_rows
  («by» : Slice seed_engine.k.K) (m : Std.Usize) (bits : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len bits
  garble.put_rows_loop0 { start := 0#usize, «end» := i } «by» m bits out

/-- [frazil::garble::row_terms]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.row_terms
  (p : profile.Profile) (weight : seed_engine.k.K) (bits : Slice Std.U8)
  (seeds : Slice seed_engine.k.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← profile.Profile.impl.late p
  let i1 ← i + 1#usize
  let i2 ← 9#usize * i1
  let v ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i2
  let «by» ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) «by»
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← garble.all_factors p weight seeds s
  let i3 ← garble.row_bytes p
  let v2 := alloc.vec.Vec.with_capacity Std.U8 i3
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 := deref_mut_back1 s1
  let by1 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) by1
  let s2 := alloc.vec.Vec.deref v4
  let s3 ← profile.Profile.small p
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v6 ← garble.put_rows s2 s3.m bits v5
  ok (deref_mut_back2 v6)

/-- [frazil::garble::want]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.want_loop.body
  (v : alloc.vec.Vec items.Kit) (a : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (wants : alloc.vec.Vec sources.Want)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.Want)) (alloc.vec.Vec sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wants)
  | some g =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        g
    let block ← sources.seed a i
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Kit) v a
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        g
    let owner ← 1#u32 <<< i1
    let wants1 ←
      alloc.vec.Vec.push wants ({ block, slot := k.slot, owner } :
        sources.Want)
    let i2 ← block + 2#usize
    let wants2 ←
      alloc.vec.Vec.push wants1 ({ block := i2, slot := k.slot, owner } :
        sources.Want)
    ok (cont (iter1, wants2))

/-- [frazil::garble::want]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.want_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec items.Kit)
  (a : Std.Usize) (wants : alloc.vec.Vec sources.Want)
  (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec sources.Want)
  := do
  loop
    (fun (iter1, wants1) => garble.want_loop.body v a all iter1 wants1)
    (iter, wants)

/-- [frazil::garble::want]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.want
  (p : profile.Profile) (made : items.Made) (a : Std.Usize)
  (wants : alloc.vec.Vec sources.Want) :
  Result (alloc.vec.Vec sources.Want)
  := do
  let i ← profile.Profile.garblers p made.order.turn a
  let all ← seed_engine.program.members i
  let i1 := alloc.vec.Vec.len all
  garble.want_loop { start := 0#usize, «end» := i1 } made.kits a wants all

/-- [frazil::garble::wants]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.wants_loop.body
  (p : profile.Profile) (o : items.Order) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec items.Nonce)
  (v1 : alloc.vec.Vec items.Attempt) (v2 : alloc.vec.Vec items.Kit)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec Std.U32) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec sources.Want)
  (room : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.Want) × Std.Usize) ((alloc.vec.Vec sources.Want) × Std.Usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (out, room))
  | some a2 =>
    let i ← profile.Profile.row_panel p o.turn a2
    let i1 ← i >>> me
    let i2 ← lift (i1 &&& 1#u32)
    let out1 ←
      if i2 = 1#u32
      then
        garble.want p
          {
            order := o,
            rid := a,
            digest := a1,
            nonces := v,
            attempts := v1,
            kits := v2,
            steps := v3,
            own_step := v4
          } a2 out
      else ok out
    let i3 ← garble.sent_bytes p o.turn a2 me
    let room1 ← room + i3
    ok (cont (iter1, out1, room1))

/-- [frazil::garble::wants]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.wants_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (o : items.Order) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec items.Nonce) (v1 : alloc.vec.Vec items.Attempt)
  (v2 : alloc.vec.Vec items.Kit) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (me : Std.Usize)
  (out : alloc.vec.Vec sources.Want) (room : Std.Usize) :
  Result ((alloc.vec.Vec sources.Want) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, room1) => garble.wants_loop.body p o a a1 v v1 v2 v3 v4
      me iter1 out1 room1)
    (iter, out, room)

/-- [frazil::garble::wants]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.wants
  (p : profile.Profile) (made : items.Made) (me : Std.Usize) :
  Result ((alloc.vec.Vec sources.Want) × Std.Usize)
  := do
  let i := alloc.vec.Vec.len made.attempts
  garble.wants_loop { start := 0#usize, «end» := i } p made.order made.rid
    made.digest made.nonces made.attempts made.kits made.steps made.own_step me
    (alloc.vec.Vec.new sources.Want) 0#usize

/-- [frazil::garble::rank]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.rank_loop.body
  (all : Slice Std.Usize) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← Slice.index_usize all g
    if i = me
    then ok (cont (iter1, g))
    else ok (cont (iter1, out))

/-- [frazil::garble::rank]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.rank_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (me : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => garble.rank_loop.body all me iter1 out1)
    (iter, out)

/-- [frazil::garble::rank]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.rank
  (all : Slice Std.Usize) (me : Std.Usize) : Result Std.Usize := do
  let out := Slice.len all
  let i := Slice.len all
  garble.rank_loop { start := 0#usize, «end» := i } all me out

/-- [frazil::garble::put_part]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.put_part
  (p : (garble.Name × (Slice (Array Std.U8 32#usize))))
  (p1 : ((Slice Std.Usize) × Std.Usize)) (p2 : (Std.Usize × Std.Usize))
  (own : Slice seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let («name», layer) := p
  let (all, g) := p1
  let (me, b) := p2
  let i ← Slice.index_usize all g
  if i != me
  then
    let i1 ← Slice.index_usize all g
    let a ← Slice.index_usize layer i1
    let i2 ← Slice.index_usize all g
    let a1 ← garble.Name.part «name» a i2 me b
    let s ← lift (Array.to_slice a1)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  else
    if b = 0#usize
    then
      let i1 ← 2#usize * g
      let k ← Slice.index_usize own i1
      seed_engine.k.K.encode k out
    else
      let i1 ← 2#usize * g
      let k ← Slice.index_usize own i1
      let i2 ← 2#usize * g
      let i3 ← i2 + 1#usize
      let k1 ← Slice.index_usize own i3
      let k2 ← seed_engine.k.K.plus k k1
      seed_engine.k.K.encode k2 out

/-- [frazil::garble::put_parts]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.put_parts_loop.body
  (n : garble.Name) (s : Slice (Array Std.U8 32#usize)) (all : Slice Std.Usize)
  («by» : (Std.Usize × Std.Usize)) (own : Slice seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let out1 ← garble.put_part (n, s) (all, g) «by» own out
    ok (cont (iter1, out1))

/-- [frazil::garble::put_parts]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.put_parts_loop
  (iter : core.ops.range.Range Std.Usize) (n : garble.Name)
  (s : Slice (Array Std.U8 32#usize)) (all : Slice Std.Usize)
  («by» : (Std.Usize × Std.Usize)) (own : Slice seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => garble.put_parts_loop.body n s all «by» own iter1
      out1)
    (iter, out)

/-- [frazil::garble::put_parts]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.put_parts
  («at» : (garble.Name × (Slice (Array Std.U8 32#usize))))
  (all : Slice Std.Usize) («by» : (Std.Usize × Std.Usize))
  (own : Slice seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (n, s) := «at»
  let i := Slice.len all
  garble.put_parts_loop { start := 0#usize, «end» := i } n s all «by» own out

/-- [frazil::garble::parts]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.parts
  («name» : garble.Name) (layer : Slice (Array Std.U8 32#usize))
  (all : Slice Std.Usize) (me : Std.Usize) (own : Slice seed_engine.k.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len all
  let i1 ← 64#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← garble.put_parts («name», layer) all (me, 0#usize) own v1
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v4 ← garble.put_parts («name», layer) all (me, 1#usize) own v3
  ok (deref_mut_back1 v4)

/-- [frazil::garble::bundle]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.bundle_loop.body
  («name» : garble.Name) (layer : Slice (Array Std.U8 32#usize))
  (me : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != me
    then
      let a ← Slice.index_usize layer l
      let a1 ← garble.Name.part «name» a me l b
      let s ← lift (Array.to_slice a1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil::garble::bundle]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.bundle_loop
  (iter : core.ops.range.Range Std.Usize) («name» : garble.Name)
  (layer : Slice (Array Std.U8 32#usize)) (me : Std.Usize) (b : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => garble.bundle_loop.body «name» layer me b iter1 out1)
    (iter, out)

/-- [frazil::garble::bundle]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.bundle
  («name» : garble.Name) (layer : Slice (Array Std.U8 32#usize))
  (t : (Std.Usize × Std.Usize × Std.Usize)) (seed : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (n, me, b) := t
  let «from» := alloc.vec.Vec.len out
  let out1 ←
    garble.bundle_loop { start := 0#usize, «end» := n } «name» layer me b out
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) out1 { start := «from» }
  let s1 ← garble.Name.wrap «name» me b seed s
  ok (index_mut_back s1)

/-- [frazil::sealed::tables]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.tables
  (kid : Array Std.U8 64#usize) (nonce : items.Nonce) :
  Result (Option mldsa.keccak.Stream)
  := do
  let s ← lift (Array.to_slice kid)
  let o ← core.option.Option.as_ref nonce.seed
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) val ()
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let s3 ← seed_engine.hash.oracle (Rust.toStr "frazil/tables") s2
    ok (some s3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      mldsa.keccak.Stream residual

/-- [frazil::garble::garble]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.garble
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (p1 : (garble.Walk × garble.Name))
  (p2 : (items.Made × (Array Std.U8 48#usize)))
  (p3 : ((Slice Std.U8) × Std.Usize)) (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    (alloc.vec.Vec Std.U8))
  := do
  let (share, layer) := p
  let (walk, «name») := p1
  let (made, fresh) := p2
  let (parts, rank) := p3
  let s ← lift (Array.to_slice fresh)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
  let i ← lift (UScalar.cast .U8 share.me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice made.digest)
  let i1 ← lift (UScalar.cast .U8 «name».index)
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ i1, 0#u8 ]))
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Nonce)
      made.nonces «name».index
  let o ← sealed.tables «name».kid n
  let fresh1 ←
    match o with
    | none =>
      do
      let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
      seed_engine.hash.oracle (Rust.toStr "frazil/garble") s5
    | some stream => ok stream
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Nonce)
      made.nonces «name».index
  let s5 := alloc.vec.Vec.deref n1.own
  let s6 := alloc.vec.Vec.deref made.own_step
  let (arcs, _, out1) ← garble.tables walk «name» share.me (s5, s6) fresh1 out
  let i2 ← 32#usize * rank
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parts
      { start := i2 }
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s7 { «end» := 32#usize }
  let out2 ←
    garble.bundle «name» layer (share.group.profile.n, share.me, 0#usize) s8
      out1
  let i3 := Slice.len parts
  let i4 ← i3 / 2#usize
  let i5 ← 32#usize * rank
  let i6 ← i4 + i5
  let s9 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parts
      { start := i6 }
  let s10 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s9 { «end» := 32#usize }
  let out3 ←
    garble.bundle «name» layer (share.group.profile.n, share.me, 1#usize) s10
      out2
  ok (arcs, out3)

/-- [frazil::garble::xor_around]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.xor_around_loop.body
  (pad : Slice Std.U8) (period : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let i1 ← i % period
    let i2 ← Slice.index_usize pad i1
    let i3 ← Slice.index_usize rows i
    let i4 ← lift (i3 ^^^ i2)
    let s ← Slice.update rows i i4
    ok (cont (iter1, s))

/-- [frazil::garble::xor_around]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.xor_around_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8)
  (pad : Slice Std.U8) (period : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, rows1) => garble.xor_around_loop.body pad period iter1 rows1)
    (iter, rows)

/-- [frazil::garble::xor_around]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.xor_around
  (rows : Slice Std.U8) (pad : Slice Std.U8) (period : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len rows
  garble.xor_around_loop { start := 0#usize, «end» := i } rows pad period

/-- [frazil::garble::ends]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.ends
  (a : Std.Usize) (b : Std.Usize) : Result (Std.U8 × Std.U8) := do
  if a < b
  then
    let i ← lift (UScalar.cast .U8 a)
    let i1 ← lift (UScalar.cast .U8 b)
    ok (i, i1)
  else
    let i ← lift (UScalar.cast .U8 b)
    let i1 ← lift (UScalar.cast .U8 a)
    ok (i, i1)

/-- [frazil::garble::pad_rows]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.pad_rows_loop.body
  (me : Std.Usize) (period : Std.Usize) («name» : garble.Name)
  (layer : Slice (Array Std.U8 32#usize)) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pad : Slice Std.U8)
  (rows : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    (Slice Std.U8)) ((Slice Std.U8) × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, rows))
  | some o1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let (low, high) ← garble.ends me i
    let i1 ← lift (UScalar.cast .U8 «name».index)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let a ← Slice.index_usize layer i2
    let s ← lift (Array.to_slice «name».kid)
    let s1 ← lift (Array.to_slice «name».batch)
    let s2 ← lift (Array.to_slice (Array.make 3#usize [ i1, low, high ]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← seed_engine.hash.prf a (Rust.toStr "frazil/rows") s3
    let (_, pad1) ← mldsa.keccak.Stream.squeeze s4 pad
    let rows1 ← garble.xor_around rows pad1 period
    ok (cont (iter1, pad1, rows1))

/-- [frazil::garble::pad_rows]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.pad_rows_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (period : Std.Usize)
  (pad : Slice Std.U8) (rows : Slice Std.U8) («name» : garble.Name)
  (layer : Slice (Array Std.U8 32#usize)) (others : alloc.vec.Vec Std.Usize) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, rows1) => garble.pad_rows_loop.body me period «name»
      layer others iter1 pad1 rows1)
    (iter, pad, rows)

/-- [frazil::garble::pad_rows]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.pad_rows
  (p : (garble.Name × (Slice (Array Std.U8 32#usize))))
  (p1 : (Std.U32 × Std.Usize)) (period : Std.Usize) (pad : Slice Std.U8)
  (rows : Slice Std.U8) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  let («name», layer) := p
  let (panel, me) := p1
  let i ← 1#u32 <<< me
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let others ← seed_engine.program.members i2
  let i3 := alloc.vec.Vec.len others
  garble.pad_rows_loop { start := 0#usize, «end» := i3 } me period pad rows
    «name» layer others

/-- [frazil::garble::cover_rows]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.cover_rows_loop.body
  («name» : garble.Name) (rank : Std.Usize)
  (arcs : Slice (Array Std.U8 32#usize)) (without : Std.U64)
  (all : Slice Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let a ← Slice.index_usize arcs j
    let i ← len * j
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) rows
        { start := i }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := len }
    let s2 ← garble.Name.cover «name» (all, rank) j a without s1
    let s3 := index_mut_back1 s2
    let rows1 := index_mut_back s3
    ok (cont (iter1, rows1))

/-- [frazil::garble::cover_rows]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.cover_rows_loop
  (iter : core.ops.range.Range Std.Usize) («name» : garble.Name)
  (rank : Std.Usize) (arcs : Slice (Array Std.U8 32#usize)) (without : Std.U64)
  (rows : Slice Std.U8) (all : Slice Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, rows1) => garble.cover_rows_loop.body «name» rank arcs without
      all len iter1 rows1)
    (iter, rows)

/-- [frazil::garble::cover_rows]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.cover_rows
  («name» : garble.Name) (p : ((Slice Std.Usize) × Std.Usize))
  (arcs : Slice (Array Std.U8 32#usize)) (without : Std.U64)
  (rows : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let (all, rank) := p
  let i := Slice.len all
  let len ← 32#usize * i
  let i1 := Slice.len arcs
  garble.cover_rows_loop { start := 0#usize, «end» := i1 } «name» rank arcs
    without rows all len

/-- [frazil::garble::period]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.period
  (p : profile.Profile) (without : Std.U64) : Result Std.Usize := do
  let i ← rule.ROW_NUMBER
  let b ← rule.holds without i
  if b
  then garble.row_bytes p
  else let i1 ← profile.Profile.impl.late p
       let i2 ← i1 + 1#usize
       32#usize * i2

/-- [frazil::garble::rows]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.rows
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  («name» : garble.Name) (made : items.Made) (seeds : Slice seed_engine.k.K)
  (without : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let kit ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Kit)
      made.kits «name».index
  let e ← profile.Profile.small share.group.profile
  let panel ←
    profile.Profile.row_panel share.group.profile made.order.turn «name».index
  let i ← profile.Profile.slot share.group.profile kit.slot
  let i1 ← seed_engine.small.Small.lagrange_at e panel share.me i
  let weight ← seed_engine.k.K.embed e i1
  let s := alloc.vec.Vec.deref kit.bits
  let out ← garble.row_terms share.group.profile weight s seeds
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let i2 := alloc.vec.Vec.len v
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i3 ← garble.period share.group.profile without
  let (v2, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut v2)
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (_, s3) ← garble.pad_rows («name», layer) (panel, share.me) i3 s1 s2
  let v4 := deref_mut_back1 s3
  ok (deref_mut_back v4)

/-- [frazil::garble::attempt]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.attempt
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (p1 : (garble.Walk × garble.Name))
  (p2 : (items.Made × (Array Std.U8 48#usize)))
  (p3 : (sources.Expanded × Std.Usize)) (without : Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Array (Array Std.U8 64#usize) 2#usize) × (alloc.vec.Vec Std.U8))
  := do
  let (share, layer) := p
  let (_, «name») := p1
  let (made, _) := p2
  let (drawn, «at») := p3
  let i ←
    profile.Profile.garblers share.group.profile made.order.turn «name».index
  let all ← seed_engine.program.members i
  let s := alloc.vec.Vec.deref all
  let rank ← garble.rank s share.me
  let i1 := alloc.vec.Vec.len all
  let half ← 32#usize * i1
  let s1 := alloc.vec.Vec.deref all
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.k.K) drawn.own_k { start := «at» }
  let parts ← garble.parts «name» layer s1 share.me s2
  let arcs ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (Array Std.U8
      32#usize))
  let i2 := alloc.vec.Vec.len all
  let (out1, arcs1) ←
    if rank < i2
    then
      do
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) parts
      let s3 := alloc.vec.Vec.deref v
      let (arcs2, out2) ← garble.garble p p1 p2 (s3, rank) out
      ok (out2, arcs2)
    else ok (out, arcs)
  let i3 ←
    profile.Profile.row_panel share.group.profile made.order.turn «name».index
  let i4 ← i3 >>> share.me
  let i5 ← lift (i4 &&& 1#u32)
  let out2 ←
    if i5 = 1#u32
    then
      do
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          seed_engine.k.K) drawn.k { start := «at» }
      let rows ← garble.rows share layer «name» made s3 without
      let s4 := alloc.vec.Vec.deref all
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          arcs1
      let s5 := alloc.vec.Vec.deref v
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) rows
      let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s7 ← garble.cover_rows «name» (s4, rank) s5 without s6
      let v2 := deref_mut_back1 s7
      let rows1 := deref_mut_back v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) rows1
      let s8 := alloc.vec.Vec.deref v3
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s8
    else ok out1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) parts
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := half }
  let a ← garble.Name.key «name» share.me 0#usize s3
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) parts
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v1 { start := half }
  let a1 ← garble.Name.key «name» share.me 1#usize s4
  ok (Array.make 2#usize [ a, a1 ], out2)

/-- [frazil::garble::attempts]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.attempts_loop.body
  (without : Std.U64) (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize) (i : Std.Usize)
  (a5 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (a6 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (walk : garble.Walk) (drawn : sources.Expanded) (made : items.Made)
  (fresh : Array Std.U8 48#usize) (p1 : profile.Profile)
  (iter : core.ops.range.Range Std.Usize)
  (own : Slice (Array (Array Std.U8 64#usize) 2#usize))
  (out : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array (Array
    Std.U8 64#usize) 2#usize)) × (alloc.vec.Vec Std.U8) × Std.Usize) ((Slice
    (Array (Array Std.U8 64#usize) 2#usize)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own, out))
  | some a7 =>
    let (a8, out1) ←
      garble.attempt
        ({
           group :=
             {
               profile := p,
               holders := a,
               setup := a1,
               kid := a2,
               pk := v,
               t := a3,
               a := m,
               tr := a4
             },
           me := i,
           own := a5,
           lanes := v1,
           ring := v2,
           gamma := v3,
           keys := a6
         }, layer) (walk, { kid := a2, batch := made.digest, index := a7 })
        (made, fresh) (drawn, «at») without out
    let s ← Slice.update own a7 a8
    let i1 ← profile.Profile.impl.late p1
    let i2 ← i1 + 1#usize
    let i3 ← 2#usize * i2
    let i4 ← profile.Profile.row_panel p1 made.order.turn a7
    let i5 ← i4 >>> i
    let i6 ← lift (i5 &&& 1#u32)
    let i7 ← lift (UScalar.cast .Usize i6)
    let i8 ← i3 * i7
    let at1 ← «at» + i8
    ok (cont (iter1, s, out1, at1))

/-- [frazil::garble::attempts]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.attempts_loop
  (iter : core.ops.range.Range Std.Usize) (without : Std.U64)
  (own : Slice (Array (Array Std.U8 64#usize) 2#usize))
  (out : alloc.vec.Vec Std.U8) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a3 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a4 : Array Std.U8 64#usize) (i : Std.Usize) (a5 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (a6 : Array Std.U8 64#usize) (layer : Slice (Array Std.U8 32#usize))
  (walk : garble.Walk) (drawn : sources.Expanded) (made : items.Made)
  (fresh : Array Std.U8 48#usize) (p1 : profile.Profile) («at» : Std.Usize) :
  Result ((Slice (Array (Array Std.U8 64#usize) 2#usize)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, own1, out1, at1) => garble.attempts_loop.body without p a a1
      a2 v a3 m a4 i a5 v1 v2 v3 a6 layer walk drawn made fresh p1 iter1 own1
      out1 at1)
    (iter, own, out, «at»)

/-- [frazil::garble::attempts]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.attempts
  (p : (key.Share × (Slice (Array Std.U8 32#usize))))
  (p1 : (garble.Walk × sources.Expanded))
  (p2 : (items.Made × (Array Std.U8 48#usize))) (without : Std.U64)
  (own : Slice (Array (Array Std.U8 64#usize) 2#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice (Array (Array Std.U8 64#usize) 2#usize)) × (alloc.vec.Vec
    Std.U8))
  := do
  let (share, layer) := p
  let (walk, drawn) := p1
  let (made, fresh) := p2
  let i := Slice.len own
  garble.attempts_loop { start := 0#usize, «end» := i } without own out
    share.group.profile share.group.holders share.group.setup share.group.kid
    share.group.pk share.group.t share.group.a share.group.tr share.me
    share.own share.lanes share.ring share.gamma share.keys layer walk drawn
    made fresh share.group.profile 0#usize

/-- [frazil::garble::send]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.send
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (layer : Slice (Array Std.U8 32#usize)) (made : items.Made)
  (fresh : Array Std.U8 48#usize) (without : Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U8 64#usize)
    2#usize))) × (alloc.vec.Vec Std.U8))
  := do
  let start := alloc.vec.Vec.len out
  let walk ← garble.Walk.new share.group.profile
  let (wants, room) ← garble.wants share.group.profile made share.me
  let i ← room + 8#usize
  let out1 ← alloc.vec.Vec.reserve Global out i
  let s := alloc.vec.Vec.deref wants
  let s1 ← lift (Array.to_slice (Std.Array.empty sources.Want))
  let drawn ← sources.expand keys made.rid s s1
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 2#usize a
  let i1 := alloc.vec.Vec.len made.attempts
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize (core.clone.CloneArray
      64#usize core.clone.CloneU8)) a1 i1
  let own ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)))) own
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (s3, out2) ←
    garble.attempts (share, layer) (walk, drawn) (made, fresh) without s2 out1
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      out2 { start }
  ct.open_slice core.marker.CopyU8 s4
  let v2 := deref_mut_back1 s3
  let own1 := deref_mut_back v2
  ok (own1, out2)

/-- [frazil::garble::{frazil::garble::Left}::bytes]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.Left.bytes (self : garble.Left) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.rows
  let i1 := alloc.vec.Vec.len self.garbled
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.garbled 0#usize
  let i2 := alloc.vec.Vec.len v
  let i3 ← i1 * i2
  i + i3

/-- [frazil::garble::sized]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.sized_loop.body
  (p : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize parts j
    let i := alloc.vec.Vec.len v
    let i1 ← garble.sent_bytes p turn attempt j
    ok (cont (iter1, good && (i = i1)))

/-- [frazil::garble::sized]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.sized_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (turn : Std.Usize) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => garble.sized_loop.body p turn attempt parts iter1
      good1)
    (iter, good)

/-- [frazil::garble::sized]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.sized
  (p : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len parts
  garble.sized_loop { start := 0#usize, «end» := i } p turn attempt parts true

/-- [frazil::garble::take]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.take
  (left : garble.Left) (part : Slice Std.U8) («at» : Std.Usize) :
  Result garble.Left
  := do
  let left1 ←
    if «at» > 0#usize
    then
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) part
          { «end» := «at» }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let v1 ← alloc.vec.Vec.push left.garbled v
      ok { left with garbled := v1 }
    else ok left
  let i := Slice.len part
  let i1 ← i - «at»
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) left1.rows { «end» := i1 }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
      { start := «at» }
  let s2 ← garble.xor s s1
  let v := index_mut_back s2
  ok { left1 with rows := v }

/-- [frazil::garble::keep]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.keep_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (parts : Slice (alloc.vec.Vec Std.U8))
  (garblers : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : garble.Left) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × garble.Left)
    garble.Left)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize parts j
    let s1 := alloc.vec.Vec.deref v
    let i10 ← garblers >>> j
    let i11 ← lift (i10 &&& 1#u32)
    let i12 ← lift (UScalar.cast .Usize i11)
    let i13 ←
      garble.garbled_bytes
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        }
    let i14 ← i12 * i13
    let out1 ← garble.take out s1 i14
    ok (cont (iter1, out1))

/-- [frazil::garble::keep]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.keep_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (parts : Slice (alloc.vec.Vec Std.U8)) (garblers : Std.U32)
  (out : garble.Left) :
  Result garble.Left
  := do
  loop
    (fun (iter1, out1) => garble.keep_loop.body f i i1 i2 i3 a i4 r i5 i6 b s
      i7 i8 b1 g i9 parts garblers iter1 out1)
    (iter, out)

/-- [frazil::garble::keep]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.keep
  (p : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result garble.Left seed_engine.Abort)
  := do
  let i := Slice.len parts
  if i != p.n
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let b ← garble.sized p turn attempt parts
    if b
    then
      let garblers ← profile.Profile.garblers p turn attempt
      let i1 ← garble.row_bytes p
      let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
      let out ←
        garble.keep_loop { start := 0#usize, «end» := p.n } p.form p.t 
          p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late 
          p.seeds p.cheaters p.signers p.firm p.guards p.levers parts garblers
          {
            garblers,
            garbled := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
            rows := v
          }
      ok (core.result.Result.Ok out)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [frazil::garble::term_bytes]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.term_bytes (p : profile.Profile) : Result Std.Usize := do
  let i ← 5#usize * small.PACKED
  let i1 ← profile.Profile.impl.late p
  let i2 ← i1 + 1#usize
  let i3 ← i * i2
  4#usize + i3

/-- [frazil::garble::weigh]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.weigh_loop.body
  (m : small.Modulus) (weight : Std.U64) (all : Slice Std.Usize)
  (labels : Slice Std.U32) (steps : Slice Std.U32) (first : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← i / items.LABEL
    let i2 ← Slice.index_usize all i1
    let i3 ← items.LABEL * i2
    let i4 ← i % items.LABEL
    let i5 ← i3 + i4
    let i6 ← Slice.index_usize steps i5
    let step ← lift (UScalar.cast .U64 i6)
    let i7 ← Slice.index_usize labels i
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← small.Modulus.mul m weight i8
    let i10 ← lift (core.num.U64.wrapping_mul first step)
    let i11 ← small.Modulus.add m i9 i10
    let i12 ← 1#usize + i
    let s ← Slice.update x i12 i11
    ok (cont (iter1, s))

/-- [frazil::garble::weigh]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (m : small.Modulus)
  (weight : Std.U64) (all : Slice Std.Usize) (x : Slice Std.U64)
  (labels : Slice Std.U32) (steps : Slice Std.U32) (first : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => garble.weigh_loop.body m weight all labels steps first
      iter1 x1)
    (iter, x)

/-- [frazil::garble::weigh]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.weigh
  (m : small.Modulus) (p : (Std.U64 × Std.U64)) (all : Slice Std.Usize)
  (p1 : ((Slice Std.U32) × (Slice Std.U32))) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (labels, steps) := p1
  let (weight, v) := p
  let first ← small.Modulus.mul m weight v
  let x1 ← Slice.update x 0#usize first
  let i := Slice.len x1
  let i1 ← i - 1#usize
  garble.weigh_loop { start := 0#usize, «end» := i1 } m weight all x1 labels
    steps first

/-- [frazil::garble::add_pad]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add_pad
  (m : small.Modulus) (p : (mldsa.keccak.Stream × Bool)) (pad : Slice Std.U64)
  (x : Slice Std.U64) :
  Result ((mldsa.keccak.Stream × Bool) × (Slice Std.U64) × (Slice Std.U64))
  := do
  let (stream, plus) := p
  let (stream1, pad1) ← small.Modulus.draw m stream pad
  if plus
  then let x1 ← garble.add m x pad1
       ok ((stream1, true), pad1, x1)
  else let x1 ← garble.sub m x pad1
       ok ((stream1, false), pad1, x1)

/-- [frazil::garble::add_pads]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.add_pads_loop.body
  (m : small.Modulus) (iter : core.ops.range.Range Std.Usize)
  (pads : Slice (mldsa.keccak.Stream × Bool)) (pad : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (mldsa.keccak.Stream × Bool)) × (Slice Std.U64) × (Slice Std.U64)) ((Slice
    (mldsa.keccak.Stream × Bool)) × (Slice Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, pad, x))
  | some o1 =>
    let (p, index_mut_back) ← Slice.index_mut_usize pads o1
    let (p1, pad1, x1) ← garble.add_pad m p pad x
    let s := index_mut_back p1
    ok (cont (iter1, s, pad1, x1))

/-- [frazil::garble::add_pads]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.add_pads_loop
  (iter : core.ops.range.Range Std.Usize) (m : small.Modulus)
  (pads : Slice (mldsa.keccak.Stream × Bool)) (pad : Slice Std.U64)
  (x : Slice Std.U64) :
  Result ((Slice (mldsa.keccak.Stream × Bool)) × (Slice Std.U64) × (Slice
    Std.U64))
  := do
  loop
    (fun (iter1, pads1, pad1, x1) => garble.add_pads_loop.body m iter1 pads1
      pad1 x1)
    (iter, pads, pad, x)

/-- [frazil::garble::add_pads]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add_pads
  (m : small.Modulus) (pads : Slice (mldsa.keccak.Stream × Bool))
  (pad : Slice Std.U64) (x : Slice Std.U64) :
  Result ((Slice (mldsa.keccak.Stream × Bool)) × (Slice Std.U64) × (Slice
    Std.U64))
  := do
  let i := Slice.len pads
  garble.add_pads_loop { start := 0#usize, «end» := i } m pads pad x

/-- [frazil::garble::put_label]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.put_label_loop.body
  (prime : small.Modulus) (label : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (room : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room)
  | some i =>
    let i1 ← Slice.index_usize label i
    let i2 ← small.Modulus.reduce prime i1
    let s ← Slice.update room i i2
    ok (cont (iter1, s))

/-- [frazil::garble::put_label]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.put_label_loop
  (iter : core.ops.range.Range Std.Usize) (prime : small.Modulus)
  (label : Slice Std.U64) (room : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, room1) => garble.put_label_loop.body prime label iter1 room1)
    (iter, room)

/-- [frazil::garble::put_label]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.put_label
  (prime : small.Modulus) (label : Slice Std.U64) (room : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len room
  let room1 ←
    garble.put_label_loop { start := 0#usize, «end» := i } prime label room
  let a ← small.Modulus.pack prime room1
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  ok (room1, out1)

/-- [frazil::garble::put_labels]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.put_labels_loop.body
  (walk : garble.Walk) (labels : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (room : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (alloc.vec.Vec Std.U8)) ((Slice Std.U64) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, out))
  | some i =>
    let i1 ← i % 5#usize
    let (prime, n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus
        × Std.Usize × Std.U64)) walk.primes i1
    let i2 ← i / 5#usize
    let i3 ← items.LABEL * i2
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) labels
        { start := i3 }
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) room
        { «end» := n }
    let (s2, out1) ← garble.put_label prime s s1 out
    let room1 := index_mut_back s2
    ok (cont (iter1, room1, out1))

/-- [frazil::garble::put_labels]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.put_labels_loop
  (iter : core.ops.range.Range Std.Usize) (walk : garble.Walk)
  (labels : Slice Std.U64) (room : Slice Std.U64) (out : alloc.vec.Vec Std.U8)
  :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, room1, out1) => garble.put_labels_loop.body walk labels iter1
      room1 out1)
    (iter, room, out)

/-- [frazil::garble::put_labels]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.put_labels
  (walk : garble.Walk) (labels : Slice Std.U64) (room : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len labels
  let i1 ← i / items.LABEL
  let i2 ← 5#usize * i1
  garble.put_labels_loop { start := 0#usize, «end» := i2 } walk labels room out

/-- [frazil::garble::terms]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.terms
  (p : profile.Profile) (me : Std.Usize)
  (p1 : (items.Attempt × (Slice Std.U32))) (answer : garble.Answer)
  (pads : Slice (mldsa.keccak.Stream × Bool)) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice (mldsa.keccak.Stream × Bool)) × (alloc.vec.Vec Std.U8))
  := do
  let (attempt, steps) := p1
  let walk ← garble.Walk.new p
  let all ← seed_engine.program.members answer.garblers
  let i := alloc.vec.Vec.len all
  let i1 ← items.LABEL * i
  let len ← 1#usize + i1
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 len
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 len
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let i2 ← small.Modulus.lagrange walk.whole answer.signers me
  let s := alloc.vec.Vec.deref all
  let s1 := alloc.vec.Vec.deref attempt.labels
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 ← garble.weigh walk.whole (i2, answer.v) s (s1, steps) s2
  let (v3, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
  let v4 := deref_mut_back1 s3
  let x1 := deref_mut_back v4
  let (v5, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x1
  let (s5, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v5)
  let (pads1, s6, s7) ← garble.add_pads walk.whole pads s4 s5
  let v6 := deref_mut_back5 s7
  let x2 := deref_mut_back4 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x2
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v7
      0#usize
  let i4 ← lift (UScalar.cast .U32 i3)
  let a ← lift (core.num.U32.to_le_bytes i4)
  let s8 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x2
  let s9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) v8 { start := 1#usize }
  let v9 := deref_mut_back3 s6
  let pad1 := deref_mut_back2 v9
  let (v10, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) pad1
  let (s10, _) ← lift (alloc.vec.Vec.deref_mut v10)
  let (_, out2) ← garble.put_labels walk s9 s10 out1
  ok (pads1, out2)

/-- [frazil::garble::add_packed]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add_packed
  (prime : small.Modulus) (b : Slice Std.U8) (label : Slice Std.U64) :
  Result (Bool × (Slice Std.U64))
  := do
  let i := Slice.len label
  let o ← small.Modulus.unpack prime b i
  match o with
  | none => ok (false, label)
  | some part =>
    let s := alloc.vec.Vec.deref part
    let label1 ← garble.add prime label s
    ok (true, label1)

/-- [frazil::garble::add_terms]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.add_terms_loop.body
  (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64)) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (labels : Slice (alloc.vec.Vec Std.U64)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64)) × Bool) ((Slice (alloc.vec.Vec Std.U64)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (labels, good))
  | some i =>
    let i1 ← i % 5#usize
    let (m, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus
        × Std.Usize × Std.U64)) v i1
    let i2 ← small.PACKED * i
    let i3 ← 4#usize + i2
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i3 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := small.PACKED }
    let (v1, index_mut_back) ← Slice.index_mut_usize labels i
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let (b1, s3) ← garble.add_packed m s1 s2
    let v2 := deref_mut_back s3
    let s4 := index_mut_back v2
    ok (cont (iter1, s4, good && b1))

/-- [frazil::garble::add_terms]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.add_terms_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64)) (b : Slice Std.U8)
  (labels : Slice (alloc.vec.Vec Std.U64)) (good : Bool) :
  Result ((Slice (alloc.vec.Vec Std.U64)) × Bool)
  := do
  loop
    (fun (iter1, labels1, good1) => garble.add_terms_loop.body v b iter1
      labels1 good1)
    (iter, labels, good)

/-- [frazil::garble::add_terms]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add_terms
  (p : profile.Profile) (walk : garble.Walk) (b : Slice Std.U8) (v : Std.U64)
  (labels : Slice (alloc.vec.Vec Std.U64)) :
  Result (Bool × Std.U64 × (Slice (alloc.vec.Vec Std.U64)))
  := do
  let i := Slice.len b
  let i1 ← garble.term_bytes p
  if i != i1
  then ok (false, v, labels)
  else
    let i2 ← Slice.index_usize b 0#usize
    let i3 ← Slice.index_usize b 1#usize
    let i4 ← Slice.index_usize b 2#usize
    let i5 ← Slice.index_usize b 3#usize
    let i6 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i2, i3, i4, i5 ]))
    let term ← lift (UScalar.cast .U64 i6)
    let v1 ← small.Modulus.add walk.whole v term
    let i7 := Slice.len labels
    let (labels1, good) ←
      garble.add_terms_loop { start := 0#usize, «end» := i7 } walk.primes b
        labels (term < walk.whole.m)
    ok (good, v1, labels1)

/-- [frazil::garble::sums]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.sums_loop0.body
  (walk : garble.Walk) (iter : core.ops.range.Range Std.Usize)
  (labels : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (garble.Walk × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (walk, labels))
  | some i =>
    let i1 ← i % 5#usize
    let (_, i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus
        × Std.Usize × Std.U64)) walk.primes i1
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
    let labels1 ← alloc.vec.Vec.push labels v
    ok (cont (iter1, labels1))

/-- [frazil::garble::sums]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (walk : garble.Walk)
  (labels : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (garble.Walk × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, labels1) => garble.sums_loop0.body walk iter1 labels1)
    (iter, labels)

/-- [frazil::garble::sums]: loop body 1:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.sums_loop1.body
  (p : profile.Profile) (walk : garble.Walk)
  (terms : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (v : Std.U64)
  (labels : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Bool) (Std.U64 × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, labels, good))
  | some j =>
    let v1 ← Slice.index_usize terms j
    let s := alloc.vec.Vec.deref v1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut labels)
    let (b, v2, s2) ← garble.add_terms p walk s v s1
    let labels1 := deref_mut_back s2
    ok (cont (iter1, v2, labels1, good && b))

/-- [frazil::garble::sums]: loop 1:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.sums_loop1
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (walk : garble.Walk) (terms : Slice (alloc.vec.Vec Std.U8)) (v : Std.U64)
  (labels : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (good : Bool) :
  Result (Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Bool)
  := do
  loop
    (fun (iter1, v1, labels1, good1) => garble.sums_loop1.body p walk terms
      iter1 v1 labels1 good1)
    (iter, v, labels, good)

/-- [frazil::garble::sums]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.sums
  (p : profile.Profile) (walk : garble.Walk)
  (terms : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let i ← profile.Profile.impl.late p
  let i1 ← i + 1#usize
  let i2 ← 5#usize * i1
  let (walk1, labels) ←
    garble.sums_loop0 { start := 0#usize, «end» := i2 } walk (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U64))
  let i3 := Slice.len terms
  let (v, labels1, good) ←
    garble.sums_loop1 { start := 0#usize, «end» := i3 } p walk1 terms 0#u64
      labels true
  if good
  then ok (some (v, labels1))
  else ok none

/-- [frazil::garble::add_row]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.add_row
  (walk : garble.Walk) (table : Slice Std.U8) (t : Std.Usize) (x : Std.Usize)
  (sum : Slice Std.U64) :
  Result (Bool × (Slice Std.U64))
  := do
  if x = 0#usize
  then ok (true, sum)
  else
    let (m, _) := walk.last
    let i ← garble.Walk.row walk t x
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) table
        { start := i }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := small.PACKED }
    garble.add_packed m s1 sum

/-- [frazil::garble::walk_to]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.walk_to_loop.body
  (last : small.Modulus) (m : small.Modulus)
  (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64))
  (last1 : small.Modulus) (count : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Option Std.Usize)) (i : Std.Usize)
  («name» : garble.Name) (g : Std.Usize) (table : Slice Std.U8) (v3 : Std.U64)
  (labels : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U64)
  (cover : alloc.vec.Vec Std.U64) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64) × Bool) ((alloc.vec.Vec Std.U64) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, good))
  | some t =>
    let (m1, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (small.Modulus
        × Std.Usize × Std.U64)) v t
    let i1 ← v3 % m1.m
    let x ← lift (UScalar.cast .Usize i1)
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let (b, s1) ←
      garble.add_row
        {
          whole := m,
          primes := v,
          last := (last1, count),
          arcs := v1,
          rows := v2,
          cells := i
        } table t x s
    let v4 ← Slice.index_usize labels t
    let s2 := alloc.vec.Vec.deref v4
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut cover)
    let s4 ←
      garble.Name.first «name»
        {
          whole := m,
          primes := v,
          last := (last1, count),
          arcs := v1,
          rows := v2,
          cells := i
        } (g, t, x) s2 s3
    let sum1 := deref_mut_back s1
    let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sum1)
    let cover1 := deref_mut_back1 s4
    let s6 := alloc.vec.Vec.deref cover1
    let s7 ← garble.sub last s5 s6
    let sum2 := deref_mut_back2 s7
    ok (cont (iter1, sum2, cover1, good && b))

/-- [frazil::garble::walk_to]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.walk_to_loop
  (last : small.Modulus) (iter : core.ops.range.Range Std.Usize)
  (m : small.Modulus) (v : alloc.vec.Vec (small.Modulus × Std.Usize × Std.U64))
  (last1 : small.Modulus) (count : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Option Std.Usize)) (i : Std.Usize)
  («name» : garble.Name) (g : Std.Usize) (table : Slice Std.U8) (v3 : Std.U64)
  (labels : Slice (alloc.vec.Vec Std.U64)) (sum : alloc.vec.Vec Std.U64)
  (cover : alloc.vec.Vec Std.U64) (good : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, sum1, cover1, good1) => garble.walk_to_loop.body last m v
      last1 count v1 v2 i «name» g table v3 labels iter1 sum1 cover1 good1)
    (iter, sum, cover, good)

/-- [frazil::garble::walk_to]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.walk_to
  (walk : garble.Walk) («name» : garble.Name) (g : Std.Usize)
  (table : Slice Std.U8) (v : Std.U64) (labels : Slice (alloc.vec.Vec Std.U64))
  :
  Result (Option (Array Std.U8 32#usize))
  := do
  let (last, count) := walk.last
  let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let cover ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let (sum1, good) ←
    garble.walk_to_loop last { start := 0#usize, «end» := 5#usize } walk.whole
      walk.primes last count walk.arcs walk.rows walk.cells «name» g table v
      labels sum cover true
  let d ← garble.Walk.end walk v
  let s := alloc.vec.Vec.deref sum1
  let out ← garble.Name.last «name» walk g d s
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      Std.Usize)) walk.rows d
  let out1 ←
    match o with
    | none => ok out
    | some row =>
      do
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let i ← garble.Walk.row walk 5#usize 1#usize
      let i1 ← 32#usize * row
      let i2 ← i + i1
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) table
          { start := i2 }
      let s3 ← garble.xor s1 s2
      ok (to_slice_mut_back s3)
  if good
  then ok (some out1)
  else ok none

/-- [frazil::garble::uncover]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.uncover_loop.body
  («name» : garble.Name) (j : Std.Usize) (keys : Slice (Array Std.U8 32#usize))
  (without : Std.U64) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s := alloc.vec.Vec.deref all
    let a ← Slice.index_usize keys g
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ← garble.Name.cover «name» (s, g) j a without s1
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [frazil::garble::uncover]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.uncover_loop
  (iter : core.ops.range.Range Std.Usize) («name» : garble.Name)
  (j : Std.Usize) (keys : Slice (Array Std.U8 32#usize)) (without : Std.U64)
  (all : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => garble.uncover_loop.body «name» j keys without all
      iter1 out1)
    (iter, out)

/-- [frazil::garble::uncover]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.uncover
  («name» : garble.Name) (left : garble.Left) (j : Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (without : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let all ← seed_engine.program.members left.garblers
  let i := alloc.vec.Vec.len all
  let i1 ← 32#usize * i
  let i2 ← i1 * j
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      left.rows { start := i2 }
  let i3 := alloc.vec.Vec.len all
  let i4 ← 32#usize * i3
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s { «end» := i4 }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let i5 := alloc.vec.Vec.len all
  garble.uncover_loop { start := 0#usize, «end» := i5 } «name» j keys without
    all out

/-- [frazil::garble::hand]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.hand
  (g : Std.Usize) (l : Std.Usize) (seed : Slice Std.U8) (bundle : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if l = g
  then alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out seed
  else
    let i ← lift (UScalar.cast_fromBool .Usize (g < l))
    let i1 ← l - i
    let i2 ← 32#usize * i1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bundle
        { start := i2 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := 32#usize }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [frazil::garble::hand_out]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.hand_out_loop.body
  (g : Std.Usize) (seed : Slice Std.U8) (bundle : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some l =>
    let (v, index_mut_back) ← Slice.index_mut_usize parts l
    let v1 ← garble.hand g l seed bundle v
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [frazil::garble::hand_out]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.hand_out_loop
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize) (seed : Slice Std.U8)
  (bundle : Slice Std.U8) (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => garble.hand_out_loop.body g seed bundle iter1
      parts1)
    (iter, parts)

/-- [frazil::garble::hand_out]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.hand_out
  (g : Std.Usize) (seed : Slice Std.U8) (bundle : Slice Std.U8)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parts
  garble.hand_out_loop { start := 0#usize, «end» := i } g seed bundle parts

/-- [frazil::garble::keys_of]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.keys_of_loop0.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) («name» : garble.Name)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (seeds : Slice Std.U8)
  (b2 : Std.Usize) (all : alloc.vec.Vec Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some g1 =>
    let i10 ← 32#usize * g1
    let i11 ← g1 + 1#usize
    let i12 ← 32#usize * i11
    let seed ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i10, «end» := i12 }
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v g1
    let i13 ←
      garble.table_bytes
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        }
    let i14 ← b2 * len
    let i15 ← i13 + i14
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i15 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s1
        { «end» := len }
    let bundle ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    let i16 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        g1
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bundle)
    let s4 ← garble.Name.wrap «name» i16 b2 seed s3
    let i17 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        g1
    let bundle1 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref bundle1
    let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut parts)
    let s7 ← garble.hand_out i17 seed s5 s6
    let parts1 := deref_mut_back1 s7
    ok (cont (iter1, parts1))

/-- [frazil::garble::keys_of]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.keys_of_loop0
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  («name» : garble.Name) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (seeds : Slice Std.U8) (b2 : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (len : Std.Usize) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => garble.keys_of_loop0.body f i i1 i2 i3 a i4 r i5 i6
      b s i7 i8 b1 g i9 «name» v seeds b2 all len iter1 parts1)
    (iter, parts)

/-- [frazil::garble::keys_of]: loop body 1:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.keys_of_loop1.body
  («name» : garble.Name) (b : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts l
    let s := alloc.vec.Vec.deref v
    let a ← garble.Name.key «name» l b s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [frazil::garble::keys_of]: loop 1:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.keys_of_loop1
  (iter : core.ops.range.Range Std.Usize) («name» : garble.Name)
  (b : Std.Usize) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => garble.keys_of_loop1.body «name» b parts iter1 out1)
    (iter, out)

/-- [frazil::garble::keys_of]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.keys_of
  (p : profile.Profile) («name» : garble.Name) (left : garble.Left)
  (seeds : Slice Std.U8) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let all ← seed_engine.program.members left.garblers
  let i ← p.n - 1#usize
  let len ← 32#usize * i
  let parts ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) p.n
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) p.n
  let i1 := alloc.vec.Vec.len all
  let parts1 ←
    garble.keys_of_loop0 { start := 0#usize, «end» := i1 } p.form p.t 
      p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds
      p.cheaters p.signers p.firm p.guards p.levers «name» left.garbled seeds b
      all len parts
  garble.keys_of_loop1 { start := 0#usize, «end» := p.n } «name» b parts1 out

/-- [frazil::garble::put_key]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.put_key
  (key1 : Option (Array Std.U8 32#usize))
  (keys : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (Bool × (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  match key1 with
  | none => ok (false, keys)
  | some key2 => let keys1 ← alloc.vec.Vec.push keys key2
                 ok (true, keys1)

/-- [frazil::garble::open]: loop body 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop_body]
def _root_.frazil.garble.open_loop.body
  (group : key.Group) (batch1 : Array Std.U8 64#usize) (index : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (walk : garble.Walk)
  (all : alloc.vec.Vec Std.Usize) (v1 : Std.U64)
  (labels : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Array Std.U8 32#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 32#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, good))
  | some g =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        g
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v g
    let s := alloc.vec.Vec.deref v2
    let i1 ← 5#usize * g
    let i2 ← g + 1#usize
    let i3 ← 5#usize * i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        (alloc.vec.Vec Std.U64)) labels { start := i1, «end» := i3 }
    let key1 ←
      garble.walk_to walk { kid := group.kid, batch := batch1, index } i s v1
        s1
    let (b, keys1) ← garble.put_key key1 keys
    ok (cont (iter1, keys1, good && b))

/-- [frazil::garble::open]: loop 0:
    Source: 'frazil/src/garble.rs' -/
@[rust_loop]
def _root_.frazil.garble.open_loop
  (group : key.Group) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (index : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (walk : garble.Walk)
  (all : alloc.vec.Vec Std.Usize)
  (keys : alloc.vec.Vec (Array Std.U8 32#usize)) (good : Bool) (v1 : Std.U64)
  (labels : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × Bool)
  := do
  loop
    (fun (iter1, keys1, good1) => garble.open_loop.body group batch1 index v
      walk all v1 labels iter1 keys1 good1)
    (iter, keys, good)

/-- [frazil::garble::open]:
    Source: 'frazil/src/garble.rs' -/
def _root_.frazil.garble.open
  (group : key.Group) (p : ((Array Std.U8 64#usize) × Std.Usize))
  (left : garble.Left) (terms : Slice (alloc.vec.Vec Std.U8))
  (without : Std.U64) :
  Result (Option (Array (alloc.vec.Vec (Array Std.U8 64#usize)) 2#usize))
  := do
  let (batch1, index) := p
  let walk ← garble.Walk.new group.profile
  let all ← seed_engine.program.members left.garblers
  let o ← garble.sums group.profile walk terms
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v, labels) := val
    let i := alloc.vec.Vec.len all
    let (keys, good) ←
      garble.open_loop group batch1 { start := 0#usize, «end» := i } index
        left.garbled walk all (alloc.vec.Vec.new (Array Std.U8 32#usize)) true
        v labels
    if good
    then
      let i1 ← garble.Walk.end walk v
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          walk.arcs i1
      let s := alloc.vec.Vec.deref keys
      let seeds ←
        garble.uncover { kid := group.kid, batch := batch1, index } left i2 s
          without
      let s1 := alloc.vec.Vec.deref seeds
      let v1 ←
        garble.keys_of group.profile
          { kid := group.kid, batch := batch1, index } left s1 0#usize
      let s2 := alloc.vec.Vec.deref seeds
      let v2 ←
        garble.keys_of group.profile
          { kid := group.kid, batch := batch1, index } left s2 1#usize
      ok (some (Array.make 2#usize [ v1, v2 ]))
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array (alloc.vec.Vec (Array Std.U8 64#usize)) 2#usize) residual

end frazil
