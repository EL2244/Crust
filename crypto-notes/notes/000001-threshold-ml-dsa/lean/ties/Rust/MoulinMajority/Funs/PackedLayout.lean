-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Coins
import Rust.MoulinMajority.Funs.Deal
import Rust.MoulinMajority.Funs.Fold
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Plain
import Rust.MoulinMajority.Funs.Rounding
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::coordinate]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.coordinate
  (self : packed.layout.Layout) (v : Std.Usize) (g : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let i ← 11#usize * v
  let i1 ← g / moulin_core.ntt.N
  let i2 ← i + i1
  let i3 ← self.c * i2
  let i4 ← g % moulin_core.ntt.N
  let i5 ← i4 % self.c
  let i6 ← i3 + i5
  let i7 ← g % moulin_core.ntt.N
  let i8 ← i7 / self.c
  ok (Array.make 2#usize [ i6, i8 ])

/-- [moulin_majority::packed::layout::rank]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.rank
  («at» : Std.Usize) (g : Std.Usize) (m : Std.Usize) : Result Std.Usize := do
  let i ← «at» + m
  let i1 ← g % m
  let i2 ← i - i1
  i2 % m

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::side]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.side
  (self : packed.layout.Layout) (group1 : group.Group) (v : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  let (side, degree) ←
    if v = 0#usize
    then do
         let v1 ← group.Group.olds group1
         ok (v1, self.d)
    else
      do
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize group1.holders
      ok (v1, group1.f)
  let i := alloc.vec.Vec.len side
  let i1 ← i - degree
  let open1 ← i1 - 1#usize
  ok (side, open1)

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::zeroed]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.zeroed
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  match n.val with
  | 3 => ok self.roots
  | 4 => let i ← 3#usize * self.b
         let i1 ← coins.COIN_BITS * self.groups
         i + i1
  | 11 => 2#usize * self.groups
  | _ =>
    let i ← n - 5#usize
    let i1 ← Array.index_usize coins.STEPS i
    i1 * self.groups

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::gives]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.gives
  (self : packed.layout.Layout) (n : Std.Usize) (v : Std.Usize) :
  Result Std.Usize
  := do
  if n = 2#usize
  then Array.index_usize self.counts v
  else
    if v > 0#usize
    then
      if n = 6#usize
      then if v = 1#usize
           then self.k * self.b
           else ok 0#usize
      else ok 0#usize
    else
      if n = 3#usize
      then 2#usize * self.roots
      else
        if n <= 10#usize
        then
          let i ← packed.layout.Layout.zeroed self n
          let i1 ← if n = 5#usize
                   then ok self.b
                   else ok 0#usize
          i + i1
        else ok 0#usize

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::got]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.Layout.got_loop.body
  (n : Std.Usize) (side : alloc.vec.Vec Std.Usize) (open1 : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : packed.layout.Layout) (group1 : group.Group)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.layout.Layout
    × group.Group × (alloc.vec.Vec Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some g =>
    let (self1, group2, b) ←
      if n = 2#usize
      then
        do
        let i ← g / self.width
        let i1 := alloc.vec.Vec.len side
        let i2 ← packed.layout.rank «at» i i1
        ok (self, group1, decide (i2 < open1))
      else
        do
        let i := alloc.vec.Vec.len side
        let i1 ← packed.layout.rank «at» g i
        ok (self, group1, decide (i1 >= group1.f))
    if b
    then
      let places1 ← alloc.vec.Vec.push places g
      ok (cont (iter1, self1, group2, places1))
    else ok (cont (iter1, self1, group2, places))

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::got]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.Layout.got_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.layout.Layout)
  (group1 : group.Group) (n : Std.Usize) (side : alloc.vec.Vec Std.Usize)
  (open1 : Std.Usize) (places : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, self1, group2, places1) => packed.layout.Layout.got_loop.body
      n side open1 «at» iter1 self1 group2 places1)
    (iter, self, group1, places)

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::got]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.got
  (self : packed.layout.Layout) (group1 : group.Group) (n : Std.Usize)
  (v : Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let (side, open1) ← packed.layout.Layout.side self group1 v
  let s := alloc.vec.Vec.deref side
  let «at» ← group.position s j
  let i := alloc.vec.Vec.len side
  let i1 ← if «at» < i
           then packed.layout.Layout.gives self n v
           else ok 0#usize
  packed.layout.Layout.got_loop { start := 0#usize, «end» := i1 } self group1 n
    side open1 (alloc.vec.Vec.new Std.Usize) «at»

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::tied_of]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.tied_of
  (self : packed.layout.Layout) (live : Slice Std.Usize) (n : Std.Usize)
  (j : Std.Usize) :
  Result Std.Usize
  := do
  let e ← 11#usize * self.c
  if n = 6#usize
  then
    let i ← j / e
    let i1 ← Slice.index_usize live i
    let i2 ← e * i1
    let i3 ← j % e
    i2 + i3
  else
    let i ← e * self.candidates
    let i1 ← i + j
    let i2 ← 2#usize * self.groups
    i1 - i2

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::rest]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.rest
  (self : packed.layout.Layout) (kept : Bool) : Result Std.Usize := do
  let i ← if kept
          then self.k * self.tied
          else ok self.mixing
  self.width * i

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::tie_at]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.tie_at
  (self : packed.layout.Layout) (n : Std.Usize) (s : Std.Usize) :
  Result Std.Usize
  := do
  let i ← n / self.width
  let i1 ← self.k * i
  let i2 ← i1 + s
  let i3 ← self.width * i2
  let i4 ← n % self.width
  i3 + i4

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::mix_at]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.mix_at
  (self : packed.layout.Layout) (p : Std.Usize) : Result Std.Usize := do
  let u ← p / self.c
  let i ← u / self.width
  let i1 ← self.c * i
  let i2 ← p % self.c
  let i3 ← i1 + i2
  let i4 ← self.width * i3
  let i5 ← u % self.width
  i4 + i5

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::ahead]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.ahead
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  if n = 5#usize
  then ok self.b
  else if n = 6#usize
       then ok self.b
       else ok 0#usize

/-- [moulin_majority::packed::layout::vector]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.vector
  (v : Std.Usize) (count : Std.Usize) : Result moulin_core.pack.Vector := do
  if v < 2#usize
  then moulin_core.pack.Vector.values count
  else moulin_core.pack.Vector.values_q count

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::got_count]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.Layout.got_count_loop.body
  (n : Std.Usize) (open1 : Std.Usize) (all : Std.Usize) («at» : Std.Usize)
  (m : Std.Usize) (unit : Std.Usize) (whole : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × group.Group ×
    Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some «class» =>
    let (group2, b) ←
      if n = 2#usize
      then do
           let i ← packed.layout.rank «at» «class» m
           ok (group1, decide (i < open1))
      else
        do
        let i ← packed.layout.rank «at» «class» m
        ok (group1, decide (i >= group1.f))
    if b
    then
      let i ← whole + m
      let i1 ← i - 1#usize
      let i2 ← i1 - «class»
      let i3 ← i2 / m
      let i4 ← unit * i3
      let i5 ← whole % m
      let i6 ← if i5 = «class»
               then all % unit
               else ok 0#usize
      let i7 ← i4 + i6
      let count1 ← count + i7
      ok (cont (iter1, group2, count1))
    else ok (cont (iter1, group2, count))

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::got_count]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.Layout.got_count_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (n : Std.Usize) (open1 : Std.Usize) (all : Std.Usize) (count : Std.Usize)
  («at» : Std.Usize) (m : Std.Usize) (unit : Std.Usize) (whole : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, group2, count1) => packed.layout.Layout.got_count_loop.body n
      open1 all «at» m unit whole iter1 group2 count1)
    (iter, group1, count)

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::got_count]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.got_count
  (self : packed.layout.Layout) (group1 : group.Group) (n : Std.Usize)
  (v : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let p ← packed.layout.Layout.side self group1 v
  let all ← packed.layout.Layout.gives self n v
  let (side, open1) := p
  let s := alloc.vec.Vec.deref side
  let «at» ← group.position s j
  let m := alloc.vec.Vec.len side
  let unit ← if n = 2#usize
             then ok self.width
             else ok 1#usize
  let whole ← all / unit
  let i ← if «at» < m
          then ok m
          else ok 0#usize
  packed.layout.Layout.got_count_loop { start := 0#usize, «end» := i } group1 n
    open1 all 0#usize «at» m unit whole

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::start]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.Layout.start_loop.body
  (self : packed.layout.Layout) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let i ← packed.layout.Layout.zeroed self e
    let sum1 ← sum + i
    ok (cont (iter1, sum1))

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::start]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.Layout.start_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.layout.Layout)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => packed.layout.Layout.start_loop.body self iter1 sum1)
    (iter, sum)

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::start]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[reducible]
def _root_.moulin_majority.packed.layout.Layout.start
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  packed.layout.Layout.start_loop { start := 3#usize, «end» := n } self 0#usize

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::coverings]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.coverings
  (self : packed.layout.Layout) : Result Std.Usize := do
  let i ← self.mixing + self.tied
  let i1 ← packed.layout.Layout.start self 12#usize
  let i2 ← deal.per i1 self.width
  i + i2

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::shown]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.shown
  (self : packed.layout.Layout) (n : Std.Usize) : Result Std.Usize := do
  let i ← packed.layout.Layout.ahead self n
  let i1 ← packed.layout.Layout.zeroed self n
  let i2 ← i + i1
  let i3 ←
    if n = 11#usize
    then do
         let i4 ← coins.TIED
         let i5 ← 2#usize * i4
         i5 * self.groups
    else ok 0#usize
  i2 + i3

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::field]: loop body 1:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.Layout.field_loop0_loop0.body
  (self : packed.layout.Layout) (k : group.Kind) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8) (n : Std.Usize)
  (i4 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (field : wire.Field)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Field)
    (packed.layout.Layout × wire.Field))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, field))
  | some v3 =>
    let (side, open1) ←
      packed.layout.Layout.side self
        {
          kind := k,
          old := v,
          new := i,
          f := i1,
          new_f := i2,
          k := i3,
          holders := v1,
          joining := v2
        } v3
    let i5 ← Array.index_usize self.counts v3
    let i6 ← deal.per i5 self.width
    let s := alloc.vec.Vec.deref side
    let i7 ← group.position s i4
    let i8 := alloc.vec.Vec.len side
    let i9 ← lift (UScalar.cast_fromBool .Usize (i7 < i8))
    let i10 ← open1 - i9
    let told ← i6 * i10
    let field1 ←
      if n = 2#usize
      then
        do
        let (v4, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec moulin_core.pack.Vector)) field.entry i4
        let v5 ← packed.layout.vector v3 told
        let v6 ← alloc.vec.Vec.push v4 v5
        let v7 := index_mut_back v6
        ok { field with entry := v7 }
      else ok field
    let (v4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.pack.Vector)) field1.given i4
    let i11 ←
      packed.layout.Layout.got_count self
        {
          kind := k,
          old := v,
          new := i,
          f := i1,
          new_f := i2,
          k := i3,
          holders := v1,
          joining := v2
        } n v3 i4
    let v5 ← packed.layout.vector v3 i11
    let v6 ← alloc.vec.Vec.push v4 v5
    let v7 := index_mut_back v6
    ok (cont (iter1, { field1 with given := v7 }))

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::field]: loop 1:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.Layout.field_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : packed.layout.Layout)
  (k : group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.U8) (n : Std.Usize) (field : wire.Field)
  (i4 : Std.Usize) :
  Result (packed.layout.Layout × wire.Field)
  := do
  loop
    (fun (iter1, field1) => packed.layout.Layout.field_loop0_loop0.body self k
      v i i1 i2 i3 v1 v2 n i4 iter1 field1)
    (iter, field)

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::field]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.Layout.field_loop0.body
  (k : group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.U8) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : packed.layout.Layout)
  (field : wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.layout.Layout
    × wire.Field) wire.Field)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done field)
  | some i4 =>
    let (self1, field1) ←
      packed.layout.Layout.field_loop0_loop0
        { start := 0#usize, «end» := 3#usize } self k v i i1 i2 i3 v1 v2 n
        field i4
    if n = 2#usize
    then
      let (v3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec moulin_core.pack.Vector)) field1.entry i4
      let i5 ← self1.k - 1#usize
      let i6 ← packed.layout.Layout.coverings self1
      let i7 ← i5 * i6
      let v4 ← moulin_core.pack.Vector.values i7
      let v5 ← alloc.vec.Vec.push v3 v4
      let v6 := index_mut_back v5
      ok (cont (iter1, self1, { field1 with entry := v6 }))
    else ok (cont (iter1, self1, field1))

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::field]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.Layout.field_loop0
  (iter : core.ops.range.Range Std.Usize) (self : packed.layout.Layout)
  (k : group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.U8) (n : Std.Usize) (field : wire.Field) :
  Result wire.Field
  := do
  loop
    (fun (iter1, self1, field1) => packed.layout.Layout.field_loop0.body k v i
      i1 i2 i3 v1 v2 n iter1 self1 field1)
    (iter, self, field)

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::field]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.field
  (self : packed.layout.Layout) (group1 : group.Group) (n : Std.Usize) :
  Result wire.Field
  := do
  let i ← if n = 2#usize
          then ok 0#usize
          else packed.layout.Layout.shown self n
  let v ← moulin_core.pack.Vector.values i
  let v1 ← group.Group.olds group1
  let s := alloc.vec.Vec.deref v1
  let i1 ← if n = 2#usize
           then ok 0#usize
           else ok 1#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.pack.Vector))
      (Array.make 1#usize [ v ]) { «end» := i1 }
  let field ← wire.Field.plain group1 wire.Route.Give s s1
  let i2 := alloc.vec.Vec.len group1.old
  packed.layout.Layout.field_loop0 { start := 0#usize, «end» := i2 } self
    group1.kind group1.old group1.new group1.f group1.new_f group1.k
    group1.holders group1.joining n field

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::cover_of]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.cover_of
  (self : packed.layout.Layout) (live : Slice Std.Usize) (n : Std.Usize)
  (start : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  if n = 5#usize
  then
    if j < self.b
    then packed.layout.Layout.mix_at self j
    else
      let i ← packed.layout.Layout.ahead self n
      if j < i
      then
        let i1 ← self.width * self.mixing
        let i2 ← packed.layout.Layout.tied_of self live n j
        i1 + i2
      else
        if n = 11#usize
        then
          let i1 ← 2#usize * self.groups
          if i1 <= j
          then
            let i2 ← self.width * self.mixing
            let i3 ← packed.layout.Layout.tied_of self live n j
            i2 + i3
          else
            let i2 ← self.mixing + self.tied
            let i3 ← self.width * i2
            let i4 ← i3 + start
            let i5 ← i4 + j
            let i6 ← packed.layout.Layout.ahead self n
            i5 - i6
        else
          let i1 ← self.mixing + self.tied
          let i2 ← self.width * i1
          let i3 ← i2 + start
          let i4 ← i3 + j
          let i5 ← packed.layout.Layout.ahead self n
          i4 - i5
  else
    let i ← packed.layout.Layout.ahead self n
    if j < i
    then
      let i1 ← self.width * self.mixing
      let i2 ← packed.layout.Layout.tied_of self live n j
      i1 + i2
    else
      if n = 11#usize
      then
        let i1 ← 2#usize * self.groups
        if i1 <= j
        then
          let i2 ← self.width * self.mixing
          let i3 ← packed.layout.Layout.tied_of self live n j
          i2 + i3
        else
          let i2 ← self.mixing + self.tied
          let i3 ← self.width * i2
          let i4 ← i3 + start
          let i5 ← i4 + j
          let i6 ← packed.layout.Layout.ahead self n
          i5 - i6
      else
        let i1 ← self.mixing + self.tied
        let i2 ← self.width * i1
        let i3 ← i2 + start
        let i4 ← i3 + j
        let i5 ← packed.layout.Layout.ahead self n
        i4 - i5

/-- [moulin_majority::packed::layout::slots]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.slots_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    if s = 0#usize
    then
      let t ← moulin_corefieldScalarInst.small 0#i64
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))
    else
      let i ← lift (UScalar.hcast .I64 s)
      let i1 ← 128#i64 + i
      let t ← moulin_corefieldScalarInst.small i1
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))

/-- [moulin_majority::packed::layout::slots]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.slots_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.layout.slots_loop.body
      moulin_corefieldScalarInst iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::layout::slots]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.slots
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (first : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F k
  packed.layout.slots_loop moulin_corefieldScalarInst
    { start := first, «end» := k } out

/-- [moulin_majority::packed::layout::weights_at]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.weights_at_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (x : F) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec F) (product : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some a =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) row a
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t product
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) row a
    let t2 ← Slice.index_usize nodes a
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub x t2
    let product1 ←
      moulin_corefieldScalarInst.coreopsarithMulInst.mul product t3
    let row1 := index_mut_back t1
    ok (cont (iter1, row1, product1))

/-- [moulin_majority::packed::layout::weights_at]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.weights_at_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F) (x : F)
  (row : alloc.vec.Vec F) (product : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1, product1) => packed.layout.weights_at_loop0.body
      moulin_corefieldScalarInst nodes x iter1 row1 product1)
    (iter, row, product)

/-- [moulin_majority::packed::layout::weights_at]: loop body 1:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.weights_at_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (x : F) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec F) (product : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some back =>
    let i := Slice.len nodes
    let i1 ← i - 1#usize
    let a ← i1 - back
    let i2 := alloc.vec.Vec.len row
    let row1 ←
      if a < i2
      then
        do
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) row a
        let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t product
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) row
            a
        ok (index_mut_back t1)
      else ok row
    let t ← Slice.index_usize nodes a
    let t1 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub x t
    let product1 ←
      moulin_corefieldScalarInst.coreopsarithMulInst.mul product t1
    ok (cont (iter1, row1, product1))

/-- [moulin_majority::packed::layout::weights_at]: loop 1:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.weights_at_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F) (x : F)
  (row : alloc.vec.Vec F) (product : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1, product1) => packed.layout.weights_at_loop1.body
      moulin_corefieldScalarInst nodes x iter1 row1 product1)
    (iter, row, product)

/-- [moulin_majority::packed::layout::weights_at]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.weights_at
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (below : Slice F) (x : F) :
  Result (alloc.vec.Vec F)
  := do
  let row ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst below
  let product ← moulin_corefieldScalarInst.ONE
  let i := alloc.vec.Vec.len row
  let row1 ←
    packed.layout.weights_at_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i } nodes x row product
  let product1 ← moulin_corefieldScalarInst.ONE
  let i1 := Slice.len nodes
  packed.layout.weights_at_loop1 moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } nodes x row1 product1

/-- [moulin_majority::packed::layout::weights]: loop body 1:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.weights_loop0_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some b =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) below a
    let t1 ←
      if a = b
      then moulin_corefieldScalarInst.ONE
      else
        do
        let t2 ← Slice.index_usize nodes a
        let t3 ← Slice.index_usize nodes b
        moulin_corefieldScalarInst.coreopsarithSubInst.sub t2 t3
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t t1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) below a
    let below1 := index_mut_back t2
    ok (cont (iter1, below1))

/-- [moulin_majority::packed::layout::weights]: loop 1:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.weights_loop0_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F)
  (below : alloc.vec.Vec F) (a : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, below1) => packed.layout.weights_loop0_loop0.body
      moulin_corefieldScalarInst nodes a iter1 below1)
    (iter, below)

/-- [moulin_majority::packed::layout::weights]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.weights_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some a =>
    let i := Slice.len nodes
    let below1 ←
      packed.layout.weights_loop0_loop0 moulin_corefieldScalarInst
        { start := 0#usize, «end» := i } nodes below a
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) below1 a
    let t1 ← moulin_corefieldScalarInst.inv t
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) below1
        a
    let below2 := index_mut_back t1
    ok (cont (iter1, below2))

/-- [moulin_majority::packed::layout::weights]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.weights_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F)
  (below : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, below1) => packed.layout.weights_loop0.body
      moulin_corefieldScalarInst nodes iter1 below1)
    (iter, below)

/-- [moulin_majority::packed::layout::weights]: loop body 2:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.weights_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (targets : Slice F) (below : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let s := alloc.vec.Vec.deref below
    let t1 ← Slice.index_usize targets t
    let v ← packed.layout.weights_at moulin_corefieldScalarInst nodes s t1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [moulin_majority::packed::layout::weights]: loop 2:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.weights_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (nodes : Slice F) (targets : Slice F)
  (below : alloc.vec.Vec F) (out : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1) => packed.layout.weights_loop1.body
      moulin_corefieldScalarInst nodes targets below iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::layout::weights]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.weights
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (nodes : Slice F) (count : Std.Usize) (targets : Slice F) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let t ← moulin_corefieldScalarInst.ONE
  let below ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t count
  let i := Slice.len targets
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i
  let below1 ←
    packed.layout.weights_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := count } nodes below
  let i1 := Slice.len targets
  packed.layout.weights_loop1 moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } nodes targets below1 out

/-- [moulin_majority::packed::layout::over_256]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.over_256 : Result moulin_core.field.Fp := do
  let i ← lift (UScalar.hcast .I64 moulin_core.ntt.N)
  let f ← moulin_core.field.Fp.from_i64 i
  moulin_core.field.Fp.inv f

/-- [moulin_majority::packed::layout::sylvester]: loop body 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.layout.sylvester_loop.body
  {T : Type} (coreopsarithAddInst : moulin_core.core.ops.arith.Add T T T)
  (coreopsarithSubInst : moulin_core.core.ops.arith.Sub T T T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some n =>
    let i ← n / moulin_core.ntt.N
    let bit ← 1#usize <<< i
    let p ← n % moulin_core.ntt.N
    let i1 ← lift (p &&& bit)
    if i1 = 0#usize
    then
      let t ← Slice.index_usize x p
      let i2 ← lift (p ||| bit)
      let t1 ← Slice.index_usize x i2
      let t2 ← coreopsarithAddInst.add t t1
      let t3 ← Slice.index_usize x p
      let i3 ← lift (p ||| bit)
      let t4 ← Slice.index_usize x i3
      let t5 ← coreopsarithSubInst.sub t3 t4
      let x1 ← Slice.update x p t2
      let i4 ← lift (p ||| bit)
      let s ← Slice.update x1 i4 t5
      ok (cont (iter1, s))
    else ok (cont (iter1, x))

/-- [moulin_majority::packed::layout::sylvester]: loop 0:
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.layout.sylvester_loop
  {T : Type} (coreopsarithAddInst : moulin_core.core.ops.arith.Add T T T)
  (coreopsarithSubInst : moulin_core.core.ops.arith.Sub T T T)
  (iter : core.ops.range.Range Std.Usize) (x : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, x1) => packed.layout.sylvester_loop.body coreopsarithAddInst
      coreopsarithSubInst iter1 x1)
    (iter, x)

/-- [moulin_majority::packed::layout::sylvester]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.sylvester
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coreopsarithAddInst :
  moulin_core.core.ops.arith.Add T T T) (coreopsarithSubInst : moulin_core.core.ops.arith.Sub T T T)
  (x : Slice T) :
  Result (Slice T)
  := do
  let i ← 8#usize * moulin_core.ntt.N
  packed.layout.sylvester_loop coreopsarithAddInst coreopsarithSubInst
    { start := 0#usize, «end» := i } x

/-- [moulin_majority::packed::layout::tells]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.tells
  (i : Std.Usize) (j : Std.Usize) (g : Std.Usize) (m : Std.Usize)
  (open1 : Std.Usize) :
  Result Bool
  := do
  let dropped : Bool ←
    if i < m
    then
      do
      let i1 ← packed.layout.rank i g m
      if i1 >= open1
      then let i2 ← packed.layout.rank j g m
           ok (i2 = 0#usize)
      else ok false
    else ok false
  let i1 ← packed.layout.rank j g m
  if i1 < open1
  then if i != j
       then ok (¬ dropped)
       else ok false
  else ok false

/-- [moulin_majority::packed::layout::{moulin_majority::packed::layout::Layout}::of]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.of
  (task : committee.Task) : Result packed.layout.Layout := do
  let candidates ← rounding.candidates task
  let c ← deal.per moulin_core.ntt.N task.group.k
  let groups ← deal.per task.attempts task.group.k
  let i := alloc.vec.Vec.len task.group.old
  let width ← i - task.group.f
  let i1 ← 11#usize * c
  let b ← i1 * task.attempts
  let i2 ← plain.RUNS
  let i3 ← i2 * b
  let i4 ← coins.COIN_BITS * groups
  let roots ← i3 + i4
  let i5 ← 11#usize * task.attempts
  let i6 ← deal.per i5 width
  let mixing ← c * i6
  let i7 ← 11#usize * c
  let i8 ← i7 * candidates
  let i9 ← coins.TIED
  let i10 ← 2#usize * i9
  let i11 ← i10 * groups
  let i12 ← i8 + i11
  let tied ← deal.per i12 width
  let i13 ← 82#usize * b
  let i14 ← 3457#usize * groups
  let i15 ← i13 + i14
  let i16 ← i15 + c
  let first ← i16 + 1#usize
  let second ← moulin_core.dist.COORDINATES * task.attempts
  let first1 ← if first > second
               then ok first
               else ok second
  let pieces ← fold.pieces first1
  let i17 ← task.group.f + task.group.k
  let d ← i17 - 1#usize
  let a := Array.repeat 3#usize 0#usize
  let i18 ← Array.index_usize pieces 0#usize
  let i19 ← 2#usize * i18
  let i20 ← 4#usize + i19
  let i21 ← Array.index_usize pieces 1#usize
  let i22 ← 2#usize * i21
  let i23 ← i20 + i22
  let check ← suite.D * i23
  let i24 ←
    packed.layout.Layout.rest
      {
        k := task.group.k,
        d,
        c,
        groups,
        b,
        width,
        roots,
        mixing,
        tied,
        candidates,
        pieces,
        counts := a
      } true
  let i25 ← i24 + moulin_core.dist.COORDINATES
  let i26 ← moulin_core.ntt.N * task.attempts
  let i27 ← i25 + i26
  let i28 ← i27 + check
  let i29 ← Array.index_usize task.extra 0#usize
  let i30 ← i28 + i29
  let kept ← i30 + suite.D
  let i31 ←
    packed.layout.Layout.rest
      {
        k := task.group.k,
        d,
        c,
        groups,
        b,
        width,
        roots,
        mixing,
        tied,
        candidates,
        pieces,
        counts := a
      } false
  let i32 ←
    packed.layout.Layout.start
      {
        k := task.group.k,
        d,
        c,
        groups,
        b,
        width,
        roots,
        mixing,
        tied,
        candidates,
        pieces,
        counts := a
      } 11#usize
  let i33 ← i31 + i32
  let i34 ← 3#usize * suite.D
  let i35 ← i33 + i34
  let i36 ← moulin_core.dist.COORDINATES * candidates
  let i37 ← Array.index_usize task.extra 1#usize
  let i38 ← i36 + i37
  let i39 ← 2#usize * suite.DQ
  let i40 ← i38 + i39
  ok
    {
      k := task.group.k,
      d,
      c,
      groups,
      b,
      width,
      roots,
      mixing,
      tied,
      candidates,
      pieces,
      counts := (Array.make 3#usize [ i35, kept, i40 ])
    }

/-- [moulin_majority::packed::layout::{impl core::clone::Clone for moulin_majority::packed::layout::Layout}::clone]:
    Source: 'moulin/majority/src/packed/layout.rs' -/
def _root_.moulin_majority.packed.layout.Layout.Insts.CoreCloneClone.clone
  (self : packed.layout.Layout) : Result packed.layout.Layout := do
  ok self

/-- Trait implementation: [moulin_majority::packed::layout::{impl core::clone::Clone for moulin_majority::packed::layout::Layout}]
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[reducible]
def _root_.moulin_majority.packed.layout.Layout.Insts.CoreCloneClone : core.clone.Clone
  packed.layout.Layout := {
  clone := packed.layout.Layout.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::packed::layout::{impl core::marker::Copy for moulin_majority::packed::layout::Layout}]
    Source: 'moulin/majority/src/packed/layout.rs' -/
@[reducible]
def _root_.moulin_majority.packed.layout.Layout.Insts.CoreMarkerCopy : core.marker.Copy
  packed.layout.Layout := {
  cloneInst := packed.layout.Layout.Insts.CoreCloneClone
}

end moulin_majority
