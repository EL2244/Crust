-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Hash
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::signs::bit]:
    Source: 'moulin/lines/src/signs.rs' -/
def _root_.moulin_lines.signs.bit
  («public» : Slice Std.U8) (row : Std.Usize) (c : Std.Usize) :
  Result Std.U64
  := do
  let i ← c / 8#usize
  let i1 ← row + i
  let i2 ← Slice.index_usize «public» i1
  let i3 ← c % 8#usize
  let i4 ← i2 >>> i3
  let i5 ← lift (i4 &&& 1#u8)
  ok (UScalar.cast .U64 i5)

/-- [moulin_lines::signs::{moulin_lines::profile::Profile}::row_bytes]:
    Source: 'moulin/lines/src/signs.rs' -/
def _root_.moulin_lines.signs.Profile.row_bytes (self : profile.Profile) : Result Std.Usize := do
  let i ← self.prime + 7#usize
  i / 8#usize

/-- [moulin_lines::signs::{moulin_lines::profile::Profile}::direction_bytes]:
    Source: 'moulin/lines/src/signs.rs' -/
def _root_.moulin_lines.signs.Profile.direction_bytes
  (self : profile.Profile) : Result Std.Usize := do
  let i ← self.levels * self.prime
  let i1 ← signs.Profile.row_bytes self
  i * i1

/-- [moulin_lines::signs::{moulin_lines::profile::Profile}::row]:
    Source: 'moulin/lines/src/signs.rs' -/
def _root_.moulin_lines.signs.Profile.row
  (self : profile.Profile) (a : Std.Usize) (k : Std.Usize) (b : Std.Usize) :
  Result Std.Usize
  := do
  let i ← signs.Profile.direction_bytes self
  let i1 ← i * a
  let i2 ← signs.Profile.row_bytes self
  let i3 ← self.prime * k
  let i4 ← i3 + b
  let i5 ← i2 * i4
  i1 + i5

/-- [moulin_lines::signs::{moulin_lines::profile::Profile}::public_bytes]:
    Source: 'moulin/lines/src/signs.rs' -/
def _root_.moulin_lines.signs.Profile.public_bytes
  (self : profile.Profile) : Result Std.Usize := do
  let i ← signs.Profile.direction_bytes self
  self.directions * i

/-- [moulin_lines::signs::expand]: loop body 0:
    Source: 'moulin/lines/src/signs.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.signs.expand_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64) (session : Slice Std.U8)
  (coin : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a3 =>
    let i9 ← lift (UScalar.cast .U16 a3)
    let i10 ←
      signs.Profile.direction_bytes
        {
          prime := i,
          levels := i1,
          directions := i2,
          mixed := i3,
          counts := a,
          weights := a1,
          lengths := a2,
          own_short := i4,
          own_long := i5,
          attempts := i6,
          variance := i7,
          noise := i8
        }
    let v ← hash.signs session coin i9 i10
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [moulin_lines::signs::expand]: loop 0:
    Source: 'moulin/lines/src/signs.rs' -/
@[rust_loop]
def _root_.moulin_lines.signs.expand_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64) (session : Slice Std.U8)
  (coin : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => signs.expand_loop.body i i1 i2 i3 a a1 a2 i4 i5 i6 i7
      i8 session coin iter1 out1)
    (iter, out)

/-- [moulin_lines::signs::expand]:
    Source: 'moulin/lines/src/signs.rs' -/
def _root_.moulin_lines.signs.expand
  (profile1 : profile.Profile) (session : Slice Std.U8) (coin : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← signs.Profile.public_bytes profile1
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  signs.expand_loop { start := 0#usize, «end» := profile1.directions }
    profile1.prime profile1.levels profile1.directions profile1.mixed
    profile1.counts profile1.weights profile1.lengths profile1.own_short
    profile1.own_long profile1.attempts profile1.variance profile1.noise
    session coin out

end moulin_lines
