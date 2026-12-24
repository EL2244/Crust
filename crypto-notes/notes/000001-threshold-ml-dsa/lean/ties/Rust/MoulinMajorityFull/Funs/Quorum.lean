-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::quorum::least]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.least (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::len]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.len (self : quorum.Quorum) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.old
  i + self.new

mutual
/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::places]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.places
  (self : quorum.Quorum) (side : quorum.Side) :
  Result (core.ops.range.Range Std.Usize)
  := do
  match side with
  | quorum.Side.Coordinator => ok { start := 0#usize, «end» := 0#usize }
  | quorum.Side.Rounders =>
    let i ← quorum.Quorum.count self quorum.Side.Signers
    let i1 ← 2#usize * self.f
    let i2 ← i1 + 1#usize
    let i3 ← quorum.least i i2
    ok { start := 0#usize, «end» := i3 }
  | quorum.Side.Dealers =>
    let (k, b) ←
      match self.kind with
      | task.Kind.KeyGeneration => ok (task.Kind.KeyGeneration, false)
      | task.Kind.Batch => ok (task.Kind.Batch, false)
      | task.Kind.Resharing => ok (task.Kind.Resharing, true)
      | task.Kind.Packed => ok (task.Kind.Packed, false)
    if b
    then
      let i := alloc.vec.Vec.len self.old
      ok { start := 0#usize, «end» := i }
    else
      let i ← quorum.Quorum.count { self with kind := k } quorum.Side.Signers
      let i1 ← 2#usize * self.f
      let i2 ← i1 + 1#usize
      let i3 ← quorum.least i i2
      ok { start := 0#usize, «end» := i3 }
  | quorum.Side.Signers =>
    let b : Bool ←
      match self.kind with
      | task.Kind.KeyGeneration => ok false
      | task.Kind.Batch => ok false
      | task.Kind.Resharing => ok false
      | task.Kind.Packed => ok true
    if b
    then
      let i := alloc.vec.Vec.len self.old
      let i1 ← quorum.least i self.w
      ok { start := 0#usize, «end» := i1 }
    else
      let i := alloc.vec.Vec.len self.old
      ok { start := 0#usize, «end» := i }
  | quorum.Side.Old =>
    let i := alloc.vec.Vec.len self.old
    ok { start := 0#usize, «end» := i }
  | quorum.Side.New =>
    let i := alloc.vec.Vec.len self.old
    let i1 ← quorum.Quorum.len self
    ok { start := i, «end» := i1 }
  | quorum.Side.All =>
    let i ← quorum.Quorum.len self
    ok { start := 0#usize, «end» := i }
partial_fixpoint

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::count]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.count
  (self : quorum.Quorum) (side : quorum.Side) : Result Std.Usize := do
  let places ← quorum.Quorum.places self side
  places.end - places.start
partial_fixpoint
end

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::point]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.point
  (self : quorum.Quorum) (place : Std.Usize) : Result Std.U8 := do
  let i := alloc.vec.Vec.len self.old
  if place < i
  then
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) 
      self.old place
  else
    let i1 := alloc.vec.Vec.len self.old
    let i2 ← place - i1
    let i3 ← i2 + 1#usize
    ok (UScalar.cast .U8 i3)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::has]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.has
  (self : quorum.Quorum) (side : quorum.Side) (place : Std.Usize) :
  Result Bool
  := do
  let places ← quorum.Quorum.places self side
  if places.start <= place
  then ok (place < places.end)
  else ok false

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::weight]: loop body 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.quorum.Quorum.weight_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (self : quorum.Quorum)
  (place : Std.Usize) (i : Std.Usize) («at» : F) (above : F) (below : F)
  (other : Std.Usize) :
  Result (ControlFlow (F × F × Std.Usize) (F × F))
  := do
  if other < i
  then
    let (above1, below1) ←
      if other != place
      then
        do
        let i1 ← quorum.Quorum.point self other
        let i2 ← lift (UScalar.hcast .I64 i1)
        let point ← fieldScalarInst.small i2
        let above2 ← fieldScalarInst.coreopsarithMulInst.mul above point
        let t ← fieldScalarInst.coreopsarithSubInst.sub point «at»
        let below2 ← fieldScalarInst.coreopsarithMulInst.mul below t
        ok (above2, below2)
      else ok (above, below)
    let other1 ← other + 1#usize
    ok (cont (above1, below1, other1))
  else ok (done (above, below))

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::weight]: loop 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.quorum.Quorum.weight_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (self : quorum.Quorum)
  (place : Std.Usize) (i : Std.Usize) («at» : F) (above : F) (below : F)
  (other : Std.Usize) :
  Result (F × F)
  := do
  loop
    (fun (above1, below1, other1) => quorum.Quorum.weight_loop.body
      fieldScalarInst self place i «at» above1 below1 other1)
    (above, below, other)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::weight]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.weight
  {F : Type} (fieldScalarInst : field.Scalar F) (self : quorum.Quorum)
  (side : quorum.Side) (place : Std.Usize) :
  Result F
  := do
  let places ← quorum.Quorum.places self side
  let i ← quorum.Quorum.point self place
  let i1 ← lift (UScalar.hcast .I64 i)
  let «at» ← fieldScalarInst.small i1
  let b ← quorum.Quorum.has self side place
  let above ← if b
              then fieldScalarInst.ONE
              else fieldScalarInst.ZERO
  let below ← fieldScalarInst.ONE
  let (above1, below1) ←
    quorum.Quorum.weight_loop fieldScalarInst self place places.end «at» above
      below places.start
  let t ← fieldScalarInst.inv below1
  fieldScalarInst.coreopsarithMulInst.mul above1 t

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::is_new]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.is_new
  (self : quorum.Quorum) (place : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.old
  ok (place >= i)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::number]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.number
  (self : quorum.Quorum) (place : Std.Usize) : Result Std.U16 := do
  let i ← quorum.Quorum.point self place
  let point ← lift (UScalar.cast .U16 i)
  let b ← quorum.Quorum.is_new self place
  if b
  then point + 128#u16
  else ok point

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::part]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.part
  (self : quorum.Quorum) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let number ← quorum.Quorum.number self place
  let part := alloc.vec.Vec.with_capacity Std.U8 2#usize
  let i ← lift (UScalar.cast .U8 number)
  let part1 ← alloc.vec.Vec.push part i
  let b : Bool ←
    match self.kind with
    | task.Kind.KeyGeneration => ok false
    | task.Kind.Batch => ok false
    | task.Kind.Resharing => ok true
    | task.Kind.Packed => ok false
  if b
  then
    let i1 ← number >>> 8#i32
    let i2 ← lift (UScalar.cast .U8 i1)
    alloc.vec.Vec.push part1 i2
  else ok part1

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::wide]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.wide
  (self : quorum.Quorum) (place : Std.Usize) :
  Result (Array Std.U8 2#usize)
  := do
  let number ← quorum.Quorum.number self place
  let i ← lift (UScalar.cast .U8 number)
  let i1 ← number >>> 8#i32
  let i2 ← lift (UScalar.cast .U8 i1)
  ok (Array.make 2#usize [ i, i2 ])

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::is_dealer]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.is_dealer
  (self : quorum.Quorum) (place : Std.Usize) : Result Bool := do
  quorum.Quorum.has self quorum.Side.Dealers place

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::is_signer]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.is_signer
  (self : quorum.Quorum) (place : Std.Usize) : Result Bool := do
  quorum.Quorum.has self quorum.Side.Signers place

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::circle]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.circle
  (self : quorum.Quorum) («to» : quorum.Side) :
  Result (core.ops.range.Range Std.Usize)
  := do
  let b : Bool ←
    match «to» with
    | quorum.Side.Coordinator => ok false
    | quorum.Side.Rounders => ok false
    | quorum.Side.Dealers => ok false
    | quorum.Side.Signers => ok false
    | quorum.Side.Old => ok false
    | quorum.Side.New => ok true
    | quorum.Side.All => ok false
  let s ← if b
          then ok quorum.Side.New
          else ok quorum.Side.Dealers
  quorum.Quorum.places self s

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::degree]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.degree
  (self : quorum.Quorum) (side : quorum.Side) : Result Std.Usize := do
  let b : Bool ←
    match side with
    | quorum.Side.Coordinator => ok false
    | quorum.Side.Rounders => ok false
    | quorum.Side.Dealers => ok false
    | quorum.Side.Signers => ok false
    | quorum.Side.Old => ok false
    | quorum.Side.New => ok true
    | quorum.Side.All => ok false
  if b
  then ok self.new_f
  else ok self.f

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::is_seeded]: loop body 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.quorum.Quorum.is_seeded_loop.body
  (i : Std.Usize) (j : Std.Usize) (count : Std.Usize)
  (circle : core.ops.range.Range Std.Usize) (seeded : Bool) (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Bool)
  := do
  if k <= count
  then
    let (circle1, seeded1) ←
      if seeded
      then ok (circle, true)
      else
        do
        let i1 ← i + k
        let i2 ← circle.end - circle.start
        let i3 ← i1 % i2
        let i4 ← circle.start + i3
        ok (circle, decide (i4 = j))
    let k1 ← k + 1#usize
    ok (cont (circle1, seeded1, k1))
  else ok (done seeded)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::is_seeded]: loop 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.quorum.Quorum.is_seeded_loop
  (i : Std.Usize) (j : Std.Usize) (circle : core.ops.range.Range Std.Usize)
  (count : Std.Usize) (seeded : Bool) (k : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (circle1, seeded1, k1) => quorum.Quorum.is_seeded_loop.body i j count
      circle1 seeded1 k1)
    (circle, seeded, k)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::is_seeded]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.is_seeded
  (self : quorum.Quorum) («to» : quorum.Side) (i : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let circle ← quorum.Quorum.circle self «to»
  let i1 ← quorum.Quorum.degree self «to»
  let count ← i1 + 1#usize
  quorum.Quorum.is_seeded_loop i j circle count false 1#usize

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::deals]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.deals
  (self : quorum.Quorum) («to» : quorum.Side) (i : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let b ← quorum.Quorum.is_dealer self i
  if b
  then
    let b1 ← quorum.Quorum.has self «to» j
    if b1
    then
      if i != j
      then let b2 ← quorum.Quorum.is_seeded self «to» i j
           ok (¬ b2)
      else ok false
    else ok false
  else ok false

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::targeted]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.targeted
  (self : quorum.Quorum) (side : quorum.Side) :
  Result (core.ops.range.Range Std.Usize)
  := do
  let places ← quorum.Quorum.places self side
  match self.kind with
  | task.Kind.KeyGeneration => ok places
  | task.Kind.Batch => ok places
  | task.Kind.Resharing => ok places
  | task.Kind.Packed =>
    let b : Bool ←
      match side with
      | quorum.Side.Coordinator => ok false
      | quorum.Side.Rounders => ok false
      | quorum.Side.Dealers => ok false
      | quorum.Side.Signers => ok false
      | quorum.Side.Old => ok false
      | quorum.Side.New => ok true
      | quorum.Side.All => ok false
    if b
    then ok places
    else let i ← quorum.least places.end self.w
         ok { places with «end» := i }

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::others]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.others
  (self : quorum.Quorum) (side : quorum.Side) (place : Std.Usize) :
  Result Std.Usize
  := do
  let i ← quorum.Quorum.count self side
  let b ← quorum.Quorum.has self side place
  let i1 ← lift (UScalar.cast_fromBool .Usize b)
  i - i1

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::partners]: loop body 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.quorum.Quorum.partners_loop.body
  (place : Std.Usize) (i : Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (other : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (alloc.vec.Vec
    Std.Usize))
  := do
  if other < i
  then
    let partners1 ←
      if other != place
      then alloc.vec.Vec.push partners other
      else ok partners
    let other1 ← other + 1#usize
    ok (cont (partners1, other1))
  else ok (done partners)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::partners]: loop 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.quorum.Quorum.partners_loop
  (place : Std.Usize) (i : Std.Usize) (partners : alloc.vec.Vec Std.Usize)
  (other : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (partners1, other1) => quorum.Quorum.partners_loop.body place i
      partners1 other1)
    (partners, other)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::partners]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.partners
  (self : quorum.Quorum) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let b ← quorum.Quorum.is_dealer self place
  let (self1, whole) ←
    if b
    then ok (self, true)
    else
      do
      let (k, b1) ←
        match self.kind with
        | task.Kind.KeyGeneration => ok (task.Kind.KeyGeneration, false)
        | task.Kind.Batch => ok (task.Kind.Batch, false)
        | task.Kind.Resharing => ok (task.Kind.Resharing, false)
        | task.Kind.Packed => ok (task.Kind.Packed, true)
      ok ({ self with kind := k }, b1)
  let side ← if whole
             then ok quorum.Side.All
             else ok quorum.Side.Dealers
  let places ← quorum.Quorum.places self1 side
  quorum.Quorum.partners_loop place places.end (alloc.vec.Vec.new Std.Usize)
    places.start

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::points]: loop body 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.quorum.Quorum.points_loop.body
  (self : quorum.Quorum) (i : Std.Usize) (points : alloc.vec.Vec Std.U8)
  (place : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) (alloc.vec.Vec
    Std.U8))
  := do
  if place < i
  then
    let i1 ← quorum.Quorum.point self place
    let points1 ← alloc.vec.Vec.push points i1
    let place1 ← place + 1#usize
    ok (cont (points1, place1))
  else ok (done points)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::points]: loop 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.quorum.Quorum.points_loop
  (self : quorum.Quorum) (i : Std.Usize) (points : alloc.vec.Vec Std.U8)
  (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (points1, place1) => quorum.Quorum.points_loop.body self i points1
      place1)
    (points, place)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::points]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.points
  (self : quorum.Quorum) (side : quorum.Side) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let places ← quorum.Quorum.places self side
  quorum.Quorum.points_loop self places.end (alloc.vec.Vec.new Std.U8)
    places.start

/-- [moulin_majority_full::quorum::{impl core::clone::Clone for moulin_majority_full::quorum::Side}::clone]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Side.Insts.CoreCloneClone.clone
  (self : quorum.Side) : Result quorum.Side := do
  ok self

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::seeded]: loop body 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.quorum.Quorum.seeded_loop.body
  (i : Std.Usize) (circle : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (seeded : alloc.vec.Vec Std.Usize) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (alloc.vec.Vec
    Std.Usize))
  := do
  if k <= count
  then
    let i1 ← i + k
    let i2 ← circle.end - circle.start
    let i3 ← i1 % i2
    let i4 ← circle.start + i3
    let seeded1 ← alloc.vec.Vec.push seeded i4
    let k1 ← k + 1#usize
    ok (cont (seeded1, k1))
  else ok (done seeded)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::seeded]: loop 0:
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.quorum.Quorum.seeded_loop
  (i : Std.Usize) (circle : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (seeded : alloc.vec.Vec Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (seeded1, k1) => quorum.Quorum.seeded_loop.body i circle count seeded1
      k1)
    (seeded, k)

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::seeded]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.seeded
  (self : quorum.Quorum) («to» : quorum.Side) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let circle ← quorum.Quorum.circle self «to»
  let i1 ← quorum.Quorum.degree self «to»
  let count ← i1 + 1#usize
  let seeded := alloc.vec.Vec.with_capacity Std.Usize count
  quorum.Quorum.seeded_loop i circle count seeded 1#usize

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::n]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.n (self : key_share.Committee) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
      1#usize
  ok (UScalar.cast .Usize i)

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::t]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.t (self : key_share.Committee) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self
      0#usize
  ok (UScalar.cast .Usize i)

/-- [moulin_majority_full::key_share::{moulin_majority_full::key_share::Committee}::f]:
    Source: 'moulin/majority-full/src/key_share.rs' -/
def _root_.moulin_majority_full.key_share.Committee.f (self : key_share.Committee) : Result Std.Usize := do
  let i ← key_share.Committee.t self
  let i1 ← i - 1#usize
  i1 / 2#usize

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::of]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.of
  (task1 : task.Task) (committee : key_share.Committee)
  (new : Option key_share.Committee) :
  Result quorum.Quorum
  := do
  let (new1, new_f) ←
    match new with
    | none => ok (0#usize, 0#usize)
    | some new2 =>
      do
      let i ← key_share.Committee.n new2
      let i1 ← key_share.Committee.f new2
      ok (i, i1)
  let (k, k1, w) ←
    match task1.kind with
    | task.Kind.KeyGeneration =>
      let i := alloc.vec.Vec.len task1.parties
      ok (task.Kind.KeyGeneration, 1#usize, i)
    | task.Kind.Batch =>
      let i := alloc.vec.Vec.len task1.parties
      ok (task.Kind.Batch, 1#usize, i)
    | task.Kind.Resharing =>
      let i := alloc.vec.Vec.len task1.parties
      ok (task.Kind.Resharing, 1#usize, i)
    | task.Kind.Packed =>
      do
      let i ← lift (UScalar.cast .Usize task1.k)
      let i1 ← lift (UScalar.cast .Usize task1.w)
      let i2 := alloc.vec.Vec.len task1.parties
      let i3 ← quorum.least i1 i2
      ok (task.Kind.Packed, i, i3)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 task1.parties
  let i ← key_share.Committee.f committee
  let a := Array.repeat 7#usize 0#u8
  ok
    { kind := k, old := v, new := new1, f := i, new_f, k := k1, w, spare := a }

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::is_helper]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.is_helper
  (self : quorum.Quorum) (place : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.old
  if place < i
  then let b ← quorum.Quorum.is_signer self place
       ok (¬ b)
  else ok false

/-- [moulin_majority_full::quorum::least_set]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.least_set (committee : key_share.Committee) : Result Std.Usize := do
  key_share.Committee.t committee

/-- [moulin_majority_full::quorum::{moulin_majority_full::quorum::Quorum}::made]:
    Source: 'moulin/majority-full/src/quorum.rs' -/
def _root_.moulin_majority_full.quorum.Quorum.made
  (self : quorum.Quorum) (place : Std.Usize) (other : Std.Usize) :
  Result Bool
  := do
  match self.kind with
  | task.Kind.KeyGeneration => ok true
  | task.Kind.Batch => ok false
  | task.Kind.Resharing =>
    let b ← quorum.Quorum.is_new self place
    if b
    then ok true
    else quorum.Quorum.is_new self other
  | task.Kind.Packed => ok false

end moulin_majority_full
