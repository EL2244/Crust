-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Extension
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.Message
import Rust.Gyre.Funs.Poly
import Rust.Gyre.Funs.Task
import Rust.Gyre.Funs.Wire
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::deal::total]: loop body 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.total_loop0.body
  (gamma : Array Std.U32 16#usize) (iter : core.ops.range.Range Std.Usize)
  (powers : Array (Array Std.U32 16#usize) 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    16#usize) 64#usize)) (Array (Array Std.U32 16#usize) 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some j =>
    let i ← j - 1#usize
    let a ← Array.index_usize powers i
    let a1 ← extension.times a gamma
    let a2 ← Array.update powers j a1
    ok (cont (iter1, a2))

/-- [gyre::deal::total]: loop 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.total_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : Array Std.U32 16#usize)
  (powers : Array (Array Std.U32 16#usize) 64#usize) :
  Result (Array (Array Std.U32 16#usize) 64#usize)
  := do
  loop
    (fun (iter1, powers1) => deal.total_loop0.body gamma iter1 powers1)
    (iter, powers)

/-- [gyre::deal::total]: loop body 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.total_loop1_loop0.body
  (v : Slice Std.U32) (powers : Array (Array Std.U32 16#usize) 64#usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← «from» + j
    let i1 ← Slice.index_usize v i
    let a ← Array.index_usize powers j
    let sum1 ← extension.gather sum i1 a
    ok (cont (iter1, sum1))

/-- [gyre::deal::total]: loop 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.total_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (powers : Array (Array Std.U32 16#usize) 64#usize) («from» : Std.Usize)
  (sum : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => deal.total_loop1_loop0.body v powers «from» iter1
      sum1)
    (iter, sum)

/-- [gyre::deal::total]: loop body 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.total_loop1.body
  (v : Slice Std.U32) (powers : Array (Array Std.U32 16#usize) 64#usize)
  (rows : Std.Usize) (blocks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← blocks - 1#usize
    let i1 ← i - k
    let «from» ← 64#usize * i1
    let i2 ← rows - «from»
    let count ← if i2 < 64#usize
                then rows - «from»
                else ok 64#usize
    let sum := Array.repeat 16#usize 0#u64
    let sum1 ←
      deal.total_loop1_loop0 { start := 0#usize, «end» := count } v powers
        «from» sum
    let a ← Array.index_usize powers 63#usize
    let a1 ← extension.times out a
    let a2 ← extension.settle sum1
    let out1 ← extension.plus a1 a2
    ok (cont (iter1, out1))

/-- [gyre::deal::total]: loop 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.total_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (powers : Array (Array Std.U32 16#usize) 64#usize) (rows : Std.Usize)
  (blocks : Std.Usize) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => deal.total_loop1.body v powers rows blocks iter1
      out1)
    (iter, out)

/-- [gyre::deal::total]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.total
  (v : Slice Std.U32) (gamma : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  let powers := Array.repeat 64#usize gamma
  let powers1 ←
    deal.total_loop0 { start := 1#usize, «end» := 64#usize } gamma powers
  let i := Slice.len v
  let rows ← i - 16#usize
  let blocks ← core.num.Usize.div_ceil rows 64#usize
  let out ←
    deal.total_loop1 { start := 0#usize, «end» := blocks } v powers1 rows
      blocks extension.ZERO
  let a ← extension.read v rows
  extension.plus out a

/-- [gyre::deal::{gyre::deal::Shape}::named]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Shape.named
  (self : deal.Shape) (kind : Std.U8) (dealer : Std.U32) (bytes : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice self.session)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .U8 dealer)
  let input1 ← alloc.vec.Vec.push input i
  let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 bytes
  let s1 := alloc.vec.Vec.deref input2
  hash.digest kind s1

/-- [gyre::deal::{gyre::deal::Shape}::gamma]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Shape.gamma
  (self : deal.Shape) (dealer : Std.U32) (header : Slice Std.U8) :
  Result (Array Std.U32 16#usize)
  := do
  let i := alloc.vec.Vec.len self.listed
  let i1 ← 64#usize * i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) header { «end» := i1 }
  let a ← deal.Shape.named self message.OF_DEALING dealer s
  hash.challenge a

/-- [gyre::deal::{gyre::deal::Shape}::seeded]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Shape.seeded
  (self : deal.Shape) (dealer : Std.U32) (receiver : Std.U32) :
  Result Bool
  := do
  let m := alloc.vec.Vec.len self.listed
  let s := alloc.vec.Vec.deref self.listed
  let i ← wire.place s receiver
  let i1 ← i + m
  let s1 := alloc.vec.Vec.deref self.listed
  let i2 ← wire.place s1 dealer
  let i3 ← i1 - i2
  let gap ← i3 % m
  if gap >= 1#usize
  then let i4 ← self.f + 1#usize
       ok (gap <= i4)
  else ok false

/-- [gyre::deal::{gyre::deal::Shape}::seeded_parties]: loop body 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.Shape.seeded_parties_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (dealer : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let b ←
      deal.Shape.seeded
        {
          session := a,
          listed := v,
          spare := v1,
          objections := v2,
          f := i,
          len := i1
        } dealer i3
    if b
    then
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          i2
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre::deal::{gyre::deal::Shape}::seeded_parties]: loop 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.Shape.seeded_parties_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (dealer : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => deal.Shape.seeded_parties_loop.body a v v1 v2 i i1
      dealer iter1 out1)
    (iter, out)

/-- [gyre::deal::{gyre::deal::Shape}::seeded_parties]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Shape.seeded_parties
  (self : deal.Shape) (dealer : Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len self.listed
  deal.Shape.seeded_parties_loop { start := 0#usize, «end» := i } self.session
    self.listed self.spare self.objections self.f self.len dealer
    (alloc.vec.Vec.new Std.U32)

/-- [gyre::deal::PARCEL_HEAD]
    Source: 'gyre/src/deal.rs' -/
@[global_simps, irreducible]
def _root_.gyre.deal.PARCEL_HEAD : Result Std.Usize := do
  let i ← transport.SEAL_BYTES
  i + 64#usize

/-- [gyre::deal::receive]: loop body 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.receive_loop0.body
  (item : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (mine : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mine)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) mine
        c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) item
        c
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        mine c
    let v := index_mut_back i2
    ok (cont (iter1, v))

/-- [gyre::deal::receive]: loop 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.receive_loop0
  (iter : core.ops.range.Range Std.Usize) (mine : field.Shares)
  (item : alloc.vec.Vec Std.U32) :
  Result field.Shares
  := do
  loop
    (fun (iter1, mine1) => deal.receive_loop0.body item iter1 mine1)
    (iter, mine)

/-- [gyre::deal::receive]: loop body 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.receive_loop1.body
  (sums : alloc.vec.Vec Std.U32) (w : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expected)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w j
    let s := alloc.vec.Vec.deref sums
    let i1 ← 16#usize * j
    let a ← extension.read s i1
    let a1 ← extension.scaled i a
    let expected1 ← extension.plus expected a1
    ok (cont (iter1, expected1))

/-- [gyre::deal::receive]: loop 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.receive_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U32)
  (w : alloc.vec.Vec Std.U32) (expected : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, expected1) => deal.receive_loop1.body sums w iter1 expected1)
    (iter, expected)

/-- [gyre::deal::receive]: loop body 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.receive_loop2.body
  (expected : Array Std.U32 16#usize) (found : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 ← Array.index_usize found i
    let i2 ← Array.index_usize expected i
    let i3 ← lift (i1 ^^^ i2)
    let gap1 ← lift (gap ||| i3)
    ok (cont (iter1, gap1))

/-- [gyre::deal::receive]: loop 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.receive_loop2
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U32 16#usize)
  (found : Array Std.U32 16#usize) (gap : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, gap1) => deal.receive_loop2.body expected found iter1 gap1)
    (iter, gap)

/-- [gyre::deal::receive]: loop body 3:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.receive_loop3.body
  (sums : alloc.vec.Vec Std.U32) (w : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done expected)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w j
    let s := alloc.vec.Vec.deref sums
    let i1 ← 16#usize * j
    let a ← extension.read s i1
    let a1 ← extension.scaled i a
    let expected1 ← extension.plus expected a1
    ok (cont (iter1, expected1))

/-- [gyre::deal::receive]: loop 3:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.receive_loop3
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U32)
  (w : alloc.vec.Vec Std.U32) (expected : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, expected1) => deal.receive_loop3.body sums w iter1 expected1)
    (iter, expected)

/-- [gyre::deal::receive]: loop body 4:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.receive_loop4.body
  (expected : Array Std.U32 16#usize) (found : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 ← Array.index_usize found i
    let i2 ← Array.index_usize expected i
    let i3 ← lift (i1 ^^^ i2)
    let gap1 ← lift (gap ||| i3)
    ok (cont (iter1, gap1))

/-- [gyre::deal::receive]: loop 4:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.receive_loop4
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U32 16#usize)
  (found : Array Std.U32 16#usize) (gap : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, gap1) => deal.receive_loop4.body expected found iter1 gap1)
    (iter, gap)

/-- [gyre::deal::receive]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.receive
  (shape : deal.Shape) (dealer : Std.U32) (me : Std.U32)
  (header : Slice Std.U8) (parcel : Slice Std.U8)
  (link : Array Std.U8 32#usize) :
  Result (Option field.Shares)
  := do
  let mine ← hash.points link shape.session dealer me shape.len
  let i := Slice.len parcel
  let i1 ← deal.PARCEL_HEAD
  if i > i1
  then
    let i2 ← deal.PARCEL_HEAD
    let o ← wire.unpack parcel i2 shape.len
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let mine1 ←
        deal.receive_loop0 { start := 0#usize, «end» := shape.len } mine val
      let i3 := alloc.vec.Vec.len shape.listed
      let i4 ← 64#usize * i3
      let i5 ← shape.f + 1#usize
      let i6 ← 16#usize * i5
      let o1 ← wire.unpack header i4 i6
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← deal.Shape.seeded_parties shape dealer
        let s := alloc.vec.Vec.deref v
        let w ← poly.weights s me
        let i7 ← shape.f + 1#usize
        let expected ←
          deal.receive_loop1 { start := 0#usize, «end» := i7 } val1 w
            extension.ZERO
        let s1 := alloc.vec.Vec.deref mine1
        let a ← deal.Shape.gamma shape dealer header
        let found ← deal.total s1 a
        let gap ←
          deal.receive_loop2 { start := 0#usize, «end» := 16#usize } expected
            found 0#u32
        let b ← ct.open core.core.marker.CopyBool (gap = 0#u32)
        if b
        then ok (some mine1)
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          field.Shares residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        field.Shares residual
  else
    let i2 := alloc.vec.Vec.len shape.listed
    let i3 ← 64#usize * i2
    let i4 ← shape.f + 1#usize
    let i5 ← 16#usize * i4
    let o ← wire.unpack header i3 i5
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← deal.Shape.seeded_parties shape dealer
      let s := alloc.vec.Vec.deref v
      let w ← poly.weights s me
      let i6 ← shape.f + 1#usize
      let expected ←
        deal.receive_loop3 { start := 0#usize, «end» := i6 } val w
          extension.ZERO
      let s1 := alloc.vec.Vec.deref mine
      let a ← deal.Shape.gamma shape dealer header
      let found ← deal.total s1 a
      let gap ←
        deal.receive_loop4 { start := 0#usize, «end» := 16#usize } expected
          found 0#u32
      let b ← ct.open core.core.marker.CopyBool (gap = 0#u32)
      if b
      then ok (some mine)
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        field.Shares residual

/-- [gyre::deal::{gyre::deal::Shape}::parcel_len]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Shape.parcel_len
  (self : deal.Shape) (dealer : Std.U32) (receiver : Std.U32) :
  Result Std.Usize
  := do
  if dealer = receiver
  then ok 0#usize
  else
    let b ← deal.Shape.seeded self dealer receiver
    if b
    then deal.PARCEL_HEAD
    else let i ← wire.packed_len self.len
         let i1 ← deal.PARCEL_HEAD
         i1 + i

/-- [gyre::deal::{gyre::deal::Shape}::header_len]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Shape.header_len (self : deal.Shape) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.listed
  let i1 ← 64#usize * i
  let i2 ← self.f + 1#usize
  let i3 ← 16#usize * i2
  let i4 ← wire.packed_len i3
  i1 + i4

/-- [gyre::deal::extract]: loop body 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.extract_loop0_loop0.body
  (dealers : Slice Std.U32) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some k =>
    let i ← Slice.index_usize dealers k
    let i1 ← lift (UScalar.cast .U32 g)
    let i2 ← field.pow i i1
    let powers1 ← alloc.vec.Vec.push powers i2
    ok (cont (iter1, powers1))

/-- [gyre::deal::extract]: loop 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.extract_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.U32)
  (g : Std.Usize) (powers : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, powers1) => deal.extract_loop0_loop0.body dealers g iter1
      powers1)
    (iter, powers)

/-- [gyre::deal::extract]: loop body 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.extract_loop0_loop1.body
  (width : Std.Usize) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : field.Shares) (column : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        column t
    let i1 ← t * width
    let i2 ← i1 + g
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i2
    let v := index_mut_back i
    ok (cont (iter1, v, column))

/-- [gyre::deal::extract]: loop 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.extract_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (out : field.Shares) (g : Std.Usize) (column : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1, column1) => deal.extract_loop0_loop1.body width g iter1
      out1 column1)
    (iter, out, column)

/-- [gyre::deal::extract]: loop body 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.extract_loop0.body
  (dealers : Slice Std.U32) (dealt : Slice field.Shares) (rows : Std.Usize)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i := Slice.len dealers
    let powers ←
      deal.extract_loop0_loop0 { start := 0#usize, «end» := i } dealers g
        (alloc.vec.Vec.new Std.U32)
    let s := alloc.vec.Vec.deref powers
    let column ← poly.combine s dealt rows
    let out1 ←
      deal.extract_loop0_loop1 { start := 0#usize, «end» := rows } width out g
        column
    ok (cont (iter1, out1))

/-- [gyre::deal::extract]: loop 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.extract_loop0
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.U32)
  (dealt : Slice field.Shares) (rows : Std.Usize) (width : Std.Usize)
  (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => deal.extract_loop0.body dealers dealt rows width
      iter1 out1)
    (iter, out)

/-- [gyre::deal::extract]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.extract
  (dealers : Slice Std.U32) (dealt : Slice field.Shares) (f : Std.Usize)
  (len : Std.Usize) :
  Result field.Shares
  := do
  let rows ← len - 16#usize
  let i := Slice.len dealers
  let width ← i - f
  let i1 ← rows * width
  let out ← field.Shares.zeros i1
  deal.extract_loop0 { start := 0#usize, «end» := width } dealers dealt rows
    width out

/-- [gyre::deal::{impl core::ops::drop::Drop for gyre::deal::Dealing}::drop]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Dealing.Insts.CoreOpsDropDrop.drop
  (self : deal.Dealing) : Result deal.Dealing := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.links
  ok { self with links := v }

/-- [gyre::deal::parcel_fits]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.parcel_fits
  (shape : deal.Shape) (dealer : Std.U32) (receiver : Std.U32)
  (header : Slice Std.U8) (parcel : Slice Std.U8) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref shape.listed
  let i ← wire.place s receiver
  let «at» ← 64#usize * i
  let len ← deal.Shape.parcel_len shape dealer receiver
  let i1 := Slice.len parcel
  if i1 = len
  then
    let a ← hash.digest message.OF_PARCEL parcel
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let i2 ← «at» + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) header { start := «at», «end» := i2 }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    if b
    then
      let i3 ← deal.PARCEL_HEAD
      if len <= i3
      then ok true
      else
        let i4 ← deal.PARCEL_HEAD
        let o ← wire.unpack parcel i4 shape.len
        ok (core.option.Option.is_some o)
    else ok false
  else ok false

/-- [gyre::deal::header_parses]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.header_parses
  (shape : deal.Shape) (header : Slice Std.U8) : Result Bool := do
  let i := Slice.len header
  let i1 ← deal.Shape.header_len shape
  if i = i1
  then
    let i2 := alloc.vec.Vec.len shape.listed
    let i3 ← 64#usize * i2
    let i4 ← shape.f + 1#usize
    let i5 ← 16#usize * i4
    let o ← wire.unpack header i3 i5
    ok (core.option.Option.is_some o)
  else ok false

/-- [gyre::deal::item]: loop body 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.item_loop.body
  (iter : core.ops.range.Range Std.Usize) (item : field.Shares)
  (stream : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done item)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) item
        c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        stream c
    let i2 ← mldsa.ring.sub i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        item c
    let v := index_mut_back i2
    ok (cont (iter1, v, stream))

/-- [gyre::deal::item]: loop 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.item_loop
  (iter : core.ops.range.Range Std.Usize) (item : field.Shares)
  (stream : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, item1, stream1) => deal.item_loop.body iter1 item1 stream1)
    (iter, item, stream)

/-- [gyre::deal::item]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.item
  (shape : deal.Shape) (parties : Slice Std.U32) (streams : Slice field.Shares)
  (dealer : Std.U32) (party : Std.U32) (key : Array Std.U8 32#usize) :
  Result field.Shares
  := do
  let v ← poly.weights parties party
  let s := alloc.vec.Vec.deref v
  let item ← poly.combine s streams shape.len
  let stream ← hash.points key shape.session dealer party shape.len
  deal.item_loop { start := 0#usize, «end» := shape.len } item stream

/-- [gyre::deal::deal]: loop body 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.deal_loop0.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32) (dealer : Std.U32)
  (seed : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (links1 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done links1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let a1 ← hash.dealt_key seed a dealer i1
    let links2 ← alloc.vec.Vec.push links1 a1
    ok (cont (iter1, links2))

/-- [gyre::deal::deal]: loop 0:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (dealer : Std.U32) (seed : Array Std.U8 32#usize)
  (links1 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, links2) => deal.deal_loop0.body a v dealer seed iter1 links2)
    (iter, links1)

/-- [gyre::deal::deal]: loop body 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.deal_loop1.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (dealer : Std.U32) (links1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (parties : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Shares)) (alloc.vec.Vec field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done streams)
  | some j =>
    let s := alloc.vec.Vec.deref v
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        parties j
    let i2 ← wire.place s i1
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) links1 i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        parties j
    let s1 ← hash.points a1 a dealer i3 i
    let streams1 ← alloc.vec.Vec.push streams s1
    ok (cont (iter1, streams1))

/-- [gyre::deal::deal]: loop 1:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.deal_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (dealer : Std.U32)
  (links1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (parties : alloc.vec.Vec Std.U32) (streams : alloc.vec.Vec field.Shares) :
  Result (alloc.vec.Vec field.Shares)
  := do
  loop
    (fun (iter1, streams1) => deal.deal_loop1.body a v i dealer links1 parties
      iter1 streams1)
    (iter, streams)

/-- [gyre::deal::deal]: loop body 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.deal_loop2.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (dealer : Std.U32) (seals : Slice Std.U8)
  (links1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (parties : alloc.vec.Vec Std.U32) (streams : alloc.vec.Vec field.Shares)
  (iter : core.ops.range.Range Std.Usize) (header : alloc.vec.Vec Std.U8)
  (parcels : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (header, parcels))
  | some i2 =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let «from» := alloc.vec.Vec.len parcels
    let parcels1 ←
      if party != dealer
      then
        do
        let i3 ← transport.SEAL_BYTES
        let i4 ← i2 * i3
        let i5 ← i2 + 1#usize
        let i6 ← transport.SEAL_BYTES
        let i7 ← i5 * i6
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seals
            { start := i4, «end» := i7 }
        let parcels2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 parcels s
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) links1 i2
        let a2 ← hash.key_name a1 a dealer party
        let s1 ← lift (Array.to_slice a2)
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 parcels2 s1
      else ok parcels
    let parcels2 ←
      if party != dealer
      then
        do
        let b ←
          deal.Shape.seeded
            {
              session := a,
              listed := v,
              spare := v1,
              objections := v2,
              f := i,
              len := i1
            } dealer party
        if b
        then ok parcels1
        else
          let s := alloc.vec.Vec.deref parties
          let s1 := alloc.vec.Vec.deref streams
          let a1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 32#usize)) links1 i2
          let s2 ←
            deal.item
              {
                session := a,
                listed := v,
                spare := v1,
                objections := v2,
                f := i,
                len := i1
              } s s1 dealer party a1
          let s3 := alloc.vec.Vec.deref s2
          wire.pack parcels1 s3 0#usize i1
      else ok parcels1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) parcels2 { start := «from» }
    let a1 ← hash.digest message.OF_PARCEL s
    let s1 ← lift (Array.to_slice a1)
    let header1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 header s1
    ok (cont (iter1, header1, parcels2))

/-- [gyre::deal::deal]: loop 2:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.deal_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (dealer : Std.U32) (seals : Slice Std.U8)
  (links1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (parties : alloc.vec.Vec Std.U32) (streams : alloc.vec.Vec field.Shares)
  (header : alloc.vec.Vec Std.U8) (parcels : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, header1, parcels1) => deal.deal_loop2.body a v v1 v2 i i1
      dealer seals links1 parties streams iter1 header1 parcels1)
    (iter, header, parcels)

/-- [gyre::deal::deal]: loop body 3:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre.deal.deal_loop3.body
  (streams : alloc.vec.Vec field.Shares) (gamma : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Shares)
        streams j
    let s1 := alloc.vec.Vec.deref s
    let a ← deal.total s1 gamma
    let s2 ← lift (Array.to_slice a)
    let sums1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 sums s2
    ok (cont (iter1, sums1))

/-- [gyre::deal::deal]: loop 3:
    Source: 'gyre/src/deal.rs' -/
@[rust_loop]
def _root_.gyre.deal.deal_loop3
  (iter : core.ops.range.Range Std.Usize)
  (streams : alloc.vec.Vec field.Shares) (gamma : Array Std.U32 16#usize)
  (sums : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sums1) => deal.deal_loop3.body streams gamma iter1 sums1)
    (iter, sums)

/-- [gyre::deal::deal]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.deal
  (shape : deal.Shape) (dealer : Std.U32) (seed : Array Std.U8 32#usize)
  (seals : Slice Std.U8) :
  Result deal.Dealing
  := do
  let i := alloc.vec.Vec.len shape.listed
  let links1 := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) i
  let i1 := alloc.vec.Vec.len shape.listed
  let links2 ←
    deal.deal_loop0 { start := 0#usize, «end» := i1 } shape.session
      shape.listed dealer seed links1
  let parties ← deal.Shape.seeded_parties shape dealer
  let i2 := alloc.vec.Vec.len parties
  let streams ←
    deal.deal_loop1 { start := 0#usize, «end» := i2 } shape.session
      shape.listed shape.len dealer links2 parties (alloc.vec.Vec.new
      field.Shares)
  let i3 ← deal.Shape.header_len shape
  let header := alloc.vec.Vec.with_capacity Std.U8 i3
  let i4 := alloc.vec.Vec.len shape.listed
  let (header1, parcels) ←
    deal.deal_loop2 { start := 0#usize, «end» := i4 } shape.session
      shape.listed shape.spare shape.objections shape.f shape.len dealer seals
      links2 parties streams header (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref header1
  let gamma ← deal.Shape.gamma shape dealer s
  let i5 := alloc.vec.Vec.len parties
  let sums ←
    deal.deal_loop3 { start := 0#usize, «end» := i5 } streams gamma
      (alloc.vec.Vec.new Std.U32)
  let s1 := alloc.vec.Vec.deref sums
  let i6 := alloc.vec.Vec.len sums
  let header2 ← wire.pack header1 s1 0#usize i6
  let s2 := alloc.vec.Vec.deref parties
  let v ← poly.weights s2 dealer
  let s3 := alloc.vec.Vec.deref v
  let s4 := alloc.vec.Vec.deref streams
  let own ← poly.combine s3 s4 shape.len
  ok { header := header2, parcels, own, links := links2 }

/-- [gyre::deal::{impl core::clone::Clone for gyre::deal::Shape}::clone]:
    Source: 'gyre/src/deal.rs' -/
def _root_.gyre.deal.Shape.Insts.CoreCloneClone.clone
  (self : deal.Shape) : Result deal.Shape := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.session
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.listed
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.spare
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.objections
  let i ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.len)
  ok
    {
      session := a,
      listed := v,
      spare := v1,
      objections := v2,
      f := i,
      len := i1
    }

/-- Trait implementation: [gyre::deal::{impl core::clone::Clone for gyre::deal::Shape}]
    Source: 'gyre/src/deal.rs' -/
@[reducible]
def _root_.gyre.deal.Shape.Insts.CoreCloneClone : core.clone.Clone deal.Shape := {
  clone := deal.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::deal::{impl core::ops::drop::Drop for gyre::deal::Dealing}]
    Source: 'gyre/src/deal.rs' -/
@[reducible]
def _root_.gyre.deal.Dealing.Insts.CoreOpsDropDrop : core.ops.drop.Drop deal.Dealing := {
  drop := deal.Dealing.Insts.CoreOpsDropDrop.drop
}

end gyre
