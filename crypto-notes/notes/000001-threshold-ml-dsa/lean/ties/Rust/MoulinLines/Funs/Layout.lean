-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Profile
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::plane]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.plane (self : profile.Profile) : Result Std.Usize := do
  self.prime * self.prime

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::dropped]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.dropped (self : profile.Profile) : Result Std.Usize := do
  let i ← layout.Profile.plane self
  let i1 ← Array.index_usize self.counts 0#usize
  let i2 ← i - i1
  let i3 ← Array.index_usize self.counts 1#usize
  let i4 ← i2 - i3
  let i5 ← Array.index_usize self.counts 2#usize
  i4 - i5

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::lines]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.lines (self : profile.Profile) : Result Std.Usize := do
  let i ← layout.Profile.plane self
  let i1 ← self.directions * i
  let i2 ← layout.Profile.dropped self
  i1 - i2

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::point]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.point
  (self : profile.Profile) (k : Std.Usize) (y : Std.Usize) (z : Std.Usize) :
  Result Std.Usize
  := do
  let i ← self.prime * k
  let i1 ← i + y
  let i2 ← i1 * self.prime
  i2 + z

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::weight]: loop body 0:
    Source: 'moulin/lines/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.layout.Profile.weight_loop.body
  (self : profile.Profile) (kind : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64)
  (start : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.Usize)
    Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some run =>
    let a ← Array.index_usize self.lengths kind
    let length ← Array.index_usize a run
    let (weight1, iter2) ←
      if k >= start
      then
        do
        let i ← start + length
        let i1 ←
          if k < i
          then
            do
            let a1 ← Array.index_usize self.weights kind
            Array.index_usize a1 run
          else ok weight
        ok (i1, iter1)
      else ok (weight, iter1)
    let start1 ← start + length
    ok (cont (iter2, weight1, start1))

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::weight]: loop 0:
    Source: 'moulin/lines/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.layout.Profile.weight_loop
  (iter : core.ops.range.Range Std.Usize) (self : profile.Profile)
  (kind : Std.Usize) (k : Std.Usize) (weight : Std.U64) (start : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (iter1, weight1, start1) => layout.Profile.weight_loop.body self kind
      k iter1 weight1 start1)
    (iter, weight, start)

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::weight]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.weight
  (self : profile.Profile) (kind : Std.Usize) (k : Std.Usize) :
  Result Std.U64
  := do
  if kind >= profile.KINDS
  then ok 0#u64
  else
    layout.Profile.weight_loop { start := 0#usize, «end» := profile.RUNS } self
      kind k 1#u64 profile.SHORT

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::level_weights]: loop body 1:
    Source: 'moulin/lines/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.layout.Profile.level_weights_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some kind =>
    let i9 ←
      layout.Profile.weight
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
        } kind k
    let out1 ← alloc.vec.Vec.push out i9
    ok (cont (iter1, out1))

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::level_weights]: loop 1:
    Source: 'moulin/lines/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.layout.Profile.level_weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64) (out : alloc.vec.Vec Std.U64)
  (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => layout.Profile.level_weights_loop0_loop0.body i i1 i2
      i3 a a1 a2 i4 i5 i6 i7 i8 k iter1 out1)
    (iter, out)

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::level_weights]: loop body 0:
    Source: 'moulin/lines/src/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.layout.Profile.level_weights_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 3#usize) (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i9 ← profile.KINDS + 1#usize
    let out1 ←
      layout.Profile.level_weights_loop0_loop0
        { start := 0#usize, «end» := i9 } i i1 i2 i3 a a1 a2 i4 i5 i6 i7 i8 out
        k
    ok (cont (iter1, out1))

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::level_weights]: loop 0:
    Source: 'moulin/lines/src/layout.rs' -/
@[rust_loop]
def _root_.moulin_lines.layout.Profile.level_weights_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 3#usize)
  (a1 : Array (Array Std.U64 6#usize) 3#usize)
  (a2 : Array (Array Std.Usize 6#usize) 3#usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.Usize) (i7 : Std.U64) (i8 : Std.U64) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => layout.Profile.level_weights_loop0.body i i1 i2 i3 a
      a1 a2 i4 i5 i6 i7 i8 iter1 out1)
    (iter, out)

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::level_weights]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.level_weights
  (self : profile.Profile) : Result (alloc.vec.Vec Std.U64) := do
  let i ← profile.KINDS + 1#usize
  let i1 ← i * self.levels
  let out := alloc.vec.Vec.with_capacity Std.U64 i1
  layout.Profile.level_weights_loop0 { start := 0#usize, «end» := self.levels }
    self.prime self.levels self.directions self.mixed self.counts self.weights
    self.lengths self.own_short self.own_long self.attempts self.variance
    self.noise out

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::place]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.place
  (self : profile.Profile) (a : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  let skipped ←
    if a > self.mixed
    then layout.Profile.dropped self
    else ok 0#usize
  let i1 ← layout.Profile.plane self
  let i2 ← i1 * a
  let i3 ← i2 + i
  i3 - skipped

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::kind]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.kind
  (self : profile.Profile) (a : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  if a < self.mixed
  then ok 0#usize
  else
    if a = self.mixed
    then
      let i1 ← Array.index_usize self.counts 0#usize
      if i < i1
      then ok 0#usize
      else
        if a = self.mixed
        then
          let i2 ← Array.index_usize self.counts 0#usize
          let i3 ← Array.index_usize self.counts 1#usize
          let i4 ← i2 + i3
          if i < i4
          then ok 1#usize
          else
            if a > self.mixed
            then ok 2#usize
            else
              let i5 ← layout.Profile.plane self
              let i6 ← layout.Profile.dropped self
              let i7 ← i5 - i6
              if i < i7
              then ok 2#usize
              else ok profile.KINDS
        else
          if a > self.mixed
          then ok 2#usize
          else
            let i2 ← layout.Profile.plane self
            let i3 ← layout.Profile.dropped self
            let i4 ← i2 - i3
            if i < i4
            then ok 2#usize
            else ok profile.KINDS
    else
      if a = self.mixed
      then
        let i1 ← Array.index_usize self.counts 0#usize
        let i2 ← Array.index_usize self.counts 1#usize
        let i3 ← i1 + i2
        if i < i3
        then ok 1#usize
        else
          if a > self.mixed
          then ok 2#usize
          else
            let i4 ← layout.Profile.plane self
            let i5 ← layout.Profile.dropped self
            let i6 ← i4 - i5
            if i < i6
            then ok 2#usize
            else ok profile.KINDS
      else
        if a > self.mixed
        then ok 2#usize
        else
          let i1 ← layout.Profile.plane self
          let i2 ← layout.Profile.dropped self
          let i3 ← i1 - i2
          if i < i3
          then ok 2#usize
          else ok profile.KINDS

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::points]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.points (self : profile.Profile) : Result Std.Usize := do
  let i ← layout.Profile.plane self
  self.levels * i

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::outer]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.outer (self : profile.Profile) : Result Std.Usize := do
  let i ← layout.Profile.points self
  let i1 ← layout.Profile.lines self
  let i2 ← 2#usize * i1
  i + i2

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::second]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.second (self : profile.Profile) : Result Std.Usize := do
  let i ← layout.Profile.points self
  let i1 ← layout.Profile.lines self
  i + i1

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::coordinates]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.coordinates
  (self : profile.Profile) : Result Std.Usize := do
  self.attempts * moulin_core.dist.COORDINATES

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::signs]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.signs (self : profile.Profile) : Result Std.Usize := do
  let i ← layout.Profile.outer self
  let i1 ← layout.Profile.coordinates self
  i + i1

/-- [moulin_lines::layout::{moulin_lines::profile::Profile}::meets]:
    Source: 'moulin/lines/src/layout.rs' -/
def _root_.moulin_lines.layout.Profile.meets
  (self : profile.Profile) (a : Std.Usize) (b : Std.Usize) (c : Std.Usize)
  (k : Std.Usize) :
  Result Std.Usize
  := do
  let i ← a * k
  let i1 ← b + i
  let i2 ← i1 % self.prime
  let i3 ← a * a
  let i4 ← i3 * k
  let i5 ← c + i4
  let i6 ← i5 % self.prime
  layout.Profile.point self k i2 i6

end moulin_lines
