-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Decode
import Rust.Freshet.Funs.Holding
import Rust.Freshet.Funs.Label
import Rust.Freshet.Funs.Lib
import Rust.Freshet.Funs.Lock
import Rust.Freshet.Funs.Setting
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::finalization::STRIDE]
    Source: 'freshet/src/finalization.rs' -/
@[global_simps, irreducible] def _root_.freshet.finalization.STRIDE : Std.Usize := 10007#usize

/-- [freshet::finalization::add_power]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.add_power
  (z : Array Std.U32 256#usize) (g : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let i ←
    if g >= 256#usize
    then
      do
      let i1 ← g % 256#usize
      let i2 ← Array.index_usize z i1
      mldsa.ring.sub i2 1#u32
    else
      do
      let i1 ← g % 256#usize
      let i2 ← Array.index_usize z i1
      mldsa.ring.add i2 1#u32
  let i1 ← g % 256#usize
  Array.update z i1 i

/-- [freshet::finalization::advance]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.advance_loop0.body
  (choice : Array Std.Usize 4#usize) (g : Std.Usize) (m : Std.Usize)
  (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if k > 0#usize
  then
    let i ← k - 1#usize
    let i1 ← Array.index_usize choice i
    let i2 ← m - g
    let i3 ← i2 + k
    let i4 ← i3 - 1#usize
    if i1 = i4
    then let k1 ← k - 1#usize
         ok (cont k1)
    else ok (done k)
  else ok (done k)

/-- [freshet::finalization::advance]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.advance_loop0
  (choice : Array Std.Usize 4#usize) (g : Std.Usize) (m : Std.Usize)
  (k : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun k1 => finalization.advance_loop0.body choice g m k1)
    k

/-- [freshet::finalization::advance]: loop body 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.advance_loop1.body
  (iter : core.ops.range.Range Std.Usize) (choice : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done choice)
  | some j =>
    let i ← j - 1#usize
    let i1 ← Array.index_usize choice i
    let i2 ← i1 + 1#usize
    let a ← Array.update choice j i2
    ok (cont (iter1, a))

/-- [freshet::finalization::advance]: loop 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.advance_loop1
  (iter : core.ops.range.Range Std.Usize) (choice : Array Std.Usize 4#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, choice1) => finalization.advance_loop1.body iter1 choice1)
    (iter, choice)

/-- [freshet::finalization::advance]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.advance
  (choice : Array Std.Usize 4#usize) (g : Std.Usize) (m : Std.Usize) :
  Result (Bool × (Array Std.Usize 4#usize))
  := do
  let k ← finalization.advance_loop0 choice g m g
  if k = 0#usize
  then ok (false, choice)
  else
    let i ← k - 1#usize
    let i1 ← Array.index_usize choice i
    let i2 ← i1 + 1#usize
    let a ← Array.update choice i i2
    let choice1 ← finalization.advance_loop1 { start := k, «end» := g } a
    ok (true, choice1)

/-- [freshet::finalization::choices]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.choices_loop.body
  (g : Std.Usize) (m : Std.Usize) (choice : Array Std.Usize 4#usize)
  (out : alloc.vec.Vec (Array Std.Usize 4#usize)) (more : Bool) :
  Result (ControlFlow ((Array Std.Usize 4#usize) × (alloc.vec.Vec (Array
    Std.Usize 4#usize)) × Bool) (alloc.vec.Vec (Array Std.Usize 4#usize)))
  := do
  if more
  then
    let out1 ← alloc.vec.Vec.push out choice
    let (more1, choice1) ← finalization.advance choice g m
    ok (cont (choice1, out1, more1))
  else ok (done out)

/-- [freshet::finalization::choices]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.choices_loop
  (g : Std.Usize) (m : Std.Usize) (choice : Array Std.Usize 4#usize)
  (out : alloc.vec.Vec (Array Std.Usize 4#usize)) (more : Bool) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  loop
    (fun (choice1, out1, more1) => finalization.choices_loop.body g m choice1
      out1 more1)
    (choice, out, more)

/-- [freshet::finalization::choices]:
    Source: 'freshet/src/finalization.rs' -/
@[reducible]
def _root_.freshet.finalization.choices
  (g : Std.Usize) (m : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  finalization.choices_loop g m
    (Array.make 4#usize [ 0#usize, 1#usize, 2#usize, 3#usize ])
    (alloc.vec.Vec.new (Array Std.Usize 4#usize)) true

/-- [freshet::finalization::shuffle]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.shuffle_loop.body
  (draws : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (points : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k =>
    let i ← Slice.index_usize draws k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 := Slice.len points
    let i3 ← i2 - k
    let i4 ← i1 % i3
    let pick ← k + i4
    let points1 ← core.slice.Slice.swap points k pick
    ok (cont (iter1, points1))

/-- [freshet::finalization::shuffle]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.shuffle_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (draws : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, points1) => finalization.shuffle_loop.body draws iter1
      points1)
    (iter, points)

/-- [freshet::finalization::shuffle]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.shuffle
  (points : Slice Std.U32) (draws : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len points
  finalization.shuffle_loop { start := 0#usize, «end» := i } points draws

/-- [freshet::finalization::without]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.without_loop.body
  (points : Slice Std.U32) (choice : Array Std.Usize 4#usize) (g : Std.Usize)
  (group : Std.Usize) (groups : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, next))
  | some k =>
    if next < g
    then
      let i ← Array.index_usize choice next
      let i1 ← groups * i
      let i2 ← group + i1
      if k = i2
      then let next1 ← next + 1#usize
           ok (cont (iter1, out, next1))
      else
        let i3 ← Slice.index_usize points k
        let out1 ← alloc.vec.Vec.push out i3
        ok (cont (iter1, out1, next))
    else
      let i ← Slice.index_usize points k
      let out1 ← alloc.vec.Vec.push out i
      ok (cont (iter1, out1, next))

/-- [freshet::finalization::without]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.without_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (choice : Array Std.Usize 4#usize) (g : Std.Usize) (group : Std.Usize)
  (groups : Std.Usize) (out : alloc.vec.Vec Std.U32) (next : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, next1) => finalization.without_loop.body points choice g
      group groups iter1 out1 next1)
    (iter, out, next)

/-- [freshet::finalization::without]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.without
  (points : Slice Std.U32) (choice : Array Std.Usize 4#usize) (g : Std.Usize)
  (group : Std.Usize) (groups : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let (out, next) ←
    finalization.without_loop { start := 0#usize, «end» := i } points choice g
      group groups (alloc.vec.Vec.new Std.U32) 0#usize
  if next = g
  then ok out
  else ok (alloc.vec.Vec.new Std.U32)

/-- [freshet::finalization::fitting]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.fitting_loop.body
  (p : Slice Std.U32) (clear : Slice Bool) (mixed : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize clear i
    if b
    then
      let i1 ← lift (UScalar.cast .U32 i)
      let i2 ← i1 + 1#u32
      let i3 ← decode.evaluate p i2
      let i4 ← Slice.index_usize mixed i
      if i3 = i4
      then
        let i5 ← lift (UScalar.cast .U32 i)
        let i6 ← i5 + 1#u32
        let out1 ← alloc.vec.Vec.push out i6
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [freshet::finalization::fitting]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.fitting_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U32)
  (clear : Slice Bool) (mixed : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => finalization.fitting_loop.body p clear mixed iter1
      out1)
    (iter, out)

/-- [freshet::finalization::fitting]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.fitting
  (p : Slice Std.U32) (clear : Slice Bool) (mixed : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len clear
  finalization.fitting_loop { start := 0#usize, «end» := i } p clear mixed
    (alloc.vec.Vec.new Std.U32)

/-- [freshet::finalization::{freshet::finalization::Shares}::new]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.new_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some _ =>
    let values1 ← alloc.vec.Vec.push values (alloc.vec.Vec.new Std.U32)
    ok (cont (iter1, values1))

/-- [freshet::finalization::{freshet::finalization::Shares}::new]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values1) => finalization.Shares.new_loop.body iter1 values1)
    (iter, values)

/-- [freshet::finalization::{freshet::finalization::Shares}::new]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.new
  (setting1 : setting.Setting) (tab : Array Std.U8 64#usize)
  (message : Slice Std.U8) :
  Result finalization.Shares
  := do
  let dig ← label.digest tab message
  let values ←
    finalization.Shares.new_loop { start := 0#usize, «end» := setting1.n }
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  let tally ← lock.Tally.new setting1 1#u8 dig
  let v ← alloc.vec.from_elem core.clone.CloneBool false setting1.n
  ok
    {
      dig,
      tally,
      values,
      clear := v,
      failed := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
      met := 0#usize,
      spent := 0#usize,
      decodings := 0#usize
    }

/-- [freshet::finalization::{freshet::finalization::Shares}::add]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.add
  (self : finalization.Shares) (setting1 : setting.Setting) (i : Std.Usize)
  (vote : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × finalization.Shares)
  := do
  let i1 := Slice.len vote
  let i2 ← setting.Setting.second_len setting1
  if i1 != i2
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let i3 := Slice.len vote
    let i4 ← setting.Setting.share_len setting1
    let i5 ← i3 - i4
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) vote
        { start := i5 }
    let i6 ← 256#usize * setting1.groups
    let r ← range_keys.wire.get_values s i6
    match r with
    | core.result.Result.Ok values =>
      let (r1, t) ← lock.Tally.add self.tally setting1 i vote
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i7 ← i - 1#usize
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) self.values i7
        let v := index_mut_back values
        ok (core.result.Result.Ok (), { self with tally := t, values := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, { self with tally := t })
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err Abort.Malformed, self)

/-- [freshet::finalization::{freshet::finalization::Shares}::uncover]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.uncover_loop.body
  (setting1 : setting.Setting) (keys : Slice (Array Std.U32 9#usize))
  (points : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : finalization.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × finalization.Shares)
    finalization.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← Slice.index_usize points k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.clear i2
    if b
    then ok (cont (iter1, self))
    else
      let i3 ← lift (UScalar.cast .U8 i1)
      let a ← lock.value_at keys i1
      let i4 ← 256#usize * setting1.groups
      let pad ← label.pad self.dig i3 a i4
      let i5 ← i1 - 1#usize
      let (v, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) self.values i5
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
      let s1 := alloc.vec.Vec.deref pad
      let s2 ← range_keys.share.sub_values s s1
      let i6 ← i1 - 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.clear i6
      let v1 := index_mut_back1 true
      let v2 := deref_mut_back s2
      let v3 := index_mut_back v2
      ok (cont (iter1, { self with values := v3, clear := v1 }))

/-- [freshet::finalization::{freshet::finalization::Shares}::uncover]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.uncover_loop
  (iter : core.ops.range.Range Std.Usize) (self : finalization.Shares)
  (setting1 : setting.Setting) (keys : Slice (Array Std.U32 9#usize))
  (points : Slice Std.U32) :
  Result finalization.Shares
  := do
  loop
    (fun (iter1, self1) => finalization.Shares.uncover_loop.body setting1 keys
      points iter1 self1)
    (iter, self)

/-- [freshet::finalization::{freshet::finalization::Shares}::uncover]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.uncover
  (self : finalization.Shares) (setting1 : setting.Setting)
  (keys : Slice (Array Std.U32 9#usize)) (points : Slice Std.U32) :
  Result finalization.Shares
  := do
  let i := Slice.len points
  finalization.Shares.uncover_loop { start := 0#usize, «end» := i } self
    setting1 keys points

/-- [freshet::finalization::{freshet::finalization::Shares}::ranked]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.ranked_loop0.body
  (iter : core.ops.range.Range Std.Usize) (t : lock.Tally)
  (left : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lock.Tally ×
    (alloc.vec.Vec Bool)) (lock.Tally × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, left))
  | some i =>
    let i1 ← i + 1#usize
    let (b, t1) ← lock.Tally.impl.fits t i1
    let left1 ← alloc.vec.Vec.push left b
    ok (cont (iter1, t1, left1))

/-- [freshet::finalization::{freshet::finalization::Shares}::ranked]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.ranked_loop0
  (iter : core.ops.range.Range Std.Usize) (t : lock.Tally)
  (left : alloc.vec.Vec Bool) :
  Result (lock.Tally × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, t1, left1) => finalization.Shares.ranked_loop0.body iter1 t1
      left1)
    (iter, t, left)

/-- [freshet::finalization::{freshet::finalization::Shares}::ranked]: loop body 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.ranked_loop1.body
  (order : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec Bool) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Bool) × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, out))
  | some k =>
    let i ← Slice.index_usize order k
    if i >= 1#usize
    then
      let i1 ← Slice.index_usize order k
      let i2 := alloc.vec.Vec.len left
      if i1 <= i2
      then
        let i3 ← Slice.index_usize order k
        let i4 ← i3 - 1#usize
        let b ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) left
            i4
        if b
        then
          let i5 ← Slice.index_usize order k
          let i6 ← i5 - 1#usize
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Bool) left i6
          let i7 ← Slice.index_usize order k
          let i8 ← lift (UScalar.cast .U32 i7)
          let out1 ← alloc.vec.Vec.push out i8
          let left1 := index_mut_back false
          ok (cont (iter1, left1, out1))
        else ok (cont (iter1, left, out))
      else ok (cont (iter1, left, out))
    else ok (cont (iter1, left, out))

/-- [freshet::finalization::{freshet::finalization::Shares}::ranked]: loop 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.ranked_loop1
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.Usize)
  (left : alloc.vec.Vec Bool) (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, left1, out1) => finalization.Shares.ranked_loop1.body order
      iter1 left1 out1)
    (iter, left, out)

/-- [freshet::finalization::{freshet::finalization::Shares}::ranked]: loop body 2:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.ranked_loop2.body
  (left : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) left i
    if b
    then
      let i1 ← lift (UScalar.cast .U32 i)
      let i2 ← i1 + 1#u32
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [freshet::finalization::{freshet::finalization::Shares}::ranked]: loop 2:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.ranked_loop2
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => finalization.Shares.ranked_loop2.body left iter1
      out1)
    (iter, out)

/-- [freshet::finalization::{freshet::finalization::Shares}::ranked]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.ranked
  (self : finalization.Shares) (order : Slice Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × finalization.Shares)
  := do
  let i := alloc.vec.Vec.len self.clear
  let (t, left) ←
    finalization.Shares.ranked_loop0 { start := 0#usize, «end» := i }
      self.tally (alloc.vec.Vec.new Bool)
  let i1 := Slice.len order
  let (left1, out) ←
    finalization.Shares.ranked_loop1 { start := 0#usize, «end» := i1 } order
      left (alloc.vec.Vec.new Std.U32)
  let i2 := alloc.vec.Vec.len left1
  let out1 ←
    finalization.Shares.ranked_loop2 { start := 0#usize, «end» := i2 } left1
      out
  ok (out1, { self with tally := t })

/-- [freshet::finalization::{freshet::finalization::Shares}::sign]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.sign_loop0.body
  (self : finalization.Shares) (points : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let i ← Slice.index_usize points k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) self.values i2
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
    let rows1 ← alloc.vec.Vec.push rows v1
    ok (cont (iter1, rows1))

/-- [freshet::finalization::{freshet::finalization::Shares}::sign]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.sign_loop0
  (iter : core.ops.range.Range Std.Usize) (self : finalization.Shares)
  (points : Slice Std.U32) (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => finalization.Shares.sign_loop0.body self points
      iter1 rows1)
    (iter, rows)

/-- [freshet::finalization::{freshet::finalization::Shares}::sign]: loop body 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.sign_loop1.body
  (points : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32)
  (i7 : Std.Usize) (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some r =>
    let i8 ← i4 + 1#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) points
        { «end» := i8 }
    let i9 ← r % i3
    let i10 ←
      setting.Setting.slot
        {
          n := i,
          f := i1,
          t := i2,
          slots := i3,
          degree := i4,
          groups := i5,
          bits := i6,
          span := i7,
          nonce_second := a,
          inverses := v
        } i9
    let weights ←
      setting.Setting.weights
        {
          n := i,
          f := i1,
          t := i2,
          slots := i3,
          degree := i4,
          groups := i5,
          bits := i6,
          span := i7,
          nonce_second := a,
          inverses := v
        } s i10
    let (a1, index_mut_back) ← Array.index_mut_usize z r
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let s2 := alloc.vec.Vec.deref rows
    let s3 := alloc.vec.Vec.deref weights
    let i11 ← r / i3
    let i12 ← 256#usize * i11
    let v1 ← range_keys.share.blend s2 s3 i12 256#usize
    let s4 := alloc.vec.Vec.deref v1
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 s4
    let a2 := to_slice_mut_back s5
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [freshet::finalization::{freshet::finalization::Shares}::sign]: loop 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.sign_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => finalization.Shares.sign_loop1.body points i i1 i2 i3
      i4 i5 i6 i7 a v rows iter1 z1)
    (iter, z)

/-- [freshet::finalization::{freshet::finalization::Shares}::sign]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.sign
  (self : finalization.Shares) (table1 : table.Table)
  (opened : notarization.Opened) (ch : notarization.Challenge)
  (points : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i ← table1.setting.degree + 1#usize
  let rows ←
    finalization.Shares.sign_loop0 { start := 0#usize, «end» := i } self points
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 5#usize a
  let z1 ←
    finalization.Shares.sign_loop1 { start := 0#usize, «end» := 5#usize }
      points table1.setting.n table1.setting.f table1.setting.t
      table1.setting.slots table1.setting.degree table1.setting.groups
      table1.setting.bits table1.setting.span table1.setting.nonce_second
      table1.setting.inverses rows z
  let (a1, index_mut_back) ← Array.index_mut_usize z1 0#usize
  let i1 ← lift (UScalar.cast .Usize ch.entry.shift)
  let i2 ← i1 % 512#usize
  let a2 ← finalization.add_power a1 i2
  let z2 := index_mut_back a2
  let (a3, index_mut_back1) ← Array.index_mut_usize z2 1#usize
  let i3 ← lift (UScalar.cast .Usize ch.entry.shift)
  let i4 ← i3 / 512#usize
  let a4 ← finalization.add_power a3 i4
  let i5 ← ch.place / table1.terms.span
  let key ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      mldsa.verify.PublicKey) table1.keys i5
  let i6 ← FINAL_LEN
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i6
  let (s, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) out { «end» := SALT_LEN }
  let s1 ← lift (Array.to_slice opened.salt)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let s3 ← lift (Array.to_slice ch.c_tilde)
  let z3 := index_mut_back1 a4
  let s4 ← lift (Array.to_slice z3)
  let s5 ← lift (Array.to_slice ch.entry.w1)
  let out1 := index_mut_back2 s2
  let (s6, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) out1 { start := SALT_LEN }
  let (made, s7) ← mldsa.verify.PublicKey.assemble_for key ch.c s3 s4 s5 s6
  if made
  then
    let out2 := index_mut_back3 s7
    let s8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out2 { start := SALT_LEN }
    let b ← mldsa.verify.PublicKey.verify_mu key ch.mu s8
    if b
    then ok (some out2)
    else ok none
  else ok none

/-- [freshet::finalization::{freshet::finalization::Shares}::shown]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.shown_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1 i
    if b
    then
      let i1 ← lift (UScalar.cast .U8 i)
      let i2 ← i1 + 1#u8
      let out1 ← alloc.vec.Vec.push out i2
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v i
      let s := alloc.vec.Vec.deref v2
      let out2 ← range_keys.wire.put_values out1 s
      ok (cont (iter1, out2))
    else ok (cont (iter1, out))

/-- [freshet::finalization::{freshet::finalization::Shares}::shown]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.shown_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v1 : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => finalization.Shares.shown_loop.body v v1 iter1 out1)
    (iter, out)

/-- [freshet::finalization::{freshet::finalization::Shares}::shown]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.shown
  (self : finalization.Shares) (round : Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) round
  let i := alloc.vec.Vec.len self.clear
  finalization.Shares.shown_loop { start := 0#usize, «end» := i } self.values
    self.clear out

/-- [freshet::finalization::{freshet::finalization::Shares}::mixed]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.mixed_loop.body
  (self : finalization.Shares) (i : Std.Usize) (weights : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.clear i1
    if b
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) self.values i1
      let s := alloc.vec.Vec.deref v
      let i2 ← 256#usize * i
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) weights
          { «end» := i2 }
      let i3 ← range_keys.share.inner s s1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out i1
      let out1 := index_mut_back i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [freshet::finalization::{freshet::finalization::Shares}::mixed]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.mixed_loop
  (iter : core.ops.range.Range Std.Usize) (self : finalization.Shares)
  (i : Std.Usize) (weights : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => finalization.Shares.mixed_loop.body self i weights
      iter1 out1)
    (iter, out)

/-- [freshet::finalization::{freshet::finalization::Shares}::mixed]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.mixed
  (self : finalization.Shares) (setting1 : setting.Setting)
  (weights : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 setting1.n
  finalization.Shares.mixed_loop { start := 0#usize, «end» := setting1.n } self
    setting1.groups weights out

/-- [freshet::finalization::covers]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.covers_loop.body
  (whole : Slice Std.U32) (part : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some k =>
    let i := Slice.len part
    if next < i
    then
      let i1 ← Slice.index_usize whole k
      let i2 ← Slice.index_usize part next
      if i1 = i2
      then let next1 ← next + 1#usize
           ok (cont (iter1, next1))
      else ok (cont (iter1, next))
    else ok (cont (iter1, next))

/-- [freshet::finalization::covers]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.covers_loop
  (iter : core.ops.range.Range Std.Usize) (whole : Slice Std.U32)
  (part : Slice Std.U32) (next : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, next1) => finalization.covers_loop.body whole part iter1
      next1)
    (iter, next)

/-- [freshet::finalization::covers]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.covers
  (whole : Slice Std.U32) (part : Slice Std.U32) : Result Bool := do
  let i := Slice.len whole
  let next ←
    finalization.covers_loop { start := 0#usize, «end» := i } whole part
      0#usize
  let i1 := Slice.len part
  ok (next = i1)

/-- [freshet::finalization::{freshet::finalization::Shares}::tried]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.tried_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (fit : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v k
    let s := alloc.vec.Vec.deref v1
    let b ← finalization.covers fit s
    if b
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [freshet::finalization::{freshet::finalization::Shares}::tried]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.tried_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (fit : Slice Std.U32)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => finalization.Shares.tried_loop.body v fit iter1
      found1)
    (iter, found)

/-- [freshet::finalization::{freshet::finalization::Shares}::tried]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.tried
  (self : finalization.Shares) (fit : Slice Std.U32) : Result Bool := do
  let i := alloc.vec.Vec.len self.failed
  finalization.Shares.tried_loop { start := 0#usize, «end» := i } self.failed
    fit false

/-- [freshet::finalization::{freshet::finalization::Shares}::decode]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.decode_loop.body
  (kept : Slice Std.U32) (mixed : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (y : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some k =>
    let i ← Slice.index_usize kept k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let i3 ← Slice.index_usize mixed i2
    let y1 ← alloc.vec.Vec.push y i3
    ok (cont (iter1, y1))

/-- [freshet::finalization::{freshet::finalization::Shares}::decode]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.decode_loop
  (iter : core.ops.range.Range Std.Usize) (kept : Slice Std.U32)
  (mixed : Slice Std.U32) (y : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, y1) => finalization.Shares.decode_loop.body kept mixed iter1
      y1)
    (iter, y)

/-- [freshet::finalization::{freshet::finalization::Shares}::decode]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.decode
  (self : finalization.Shares) (s : setting.Setting) (kept : Slice Std.U32)
  (mixed : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × finalization.Shares)
  := do
  let b ← core.slice.Slice.is_empty kept
  if b
  then ok (alloc.vec.Vec.new Std.U32, self)
  else
    let i := Slice.len kept
    let y ←
      finalization.Shares.decode_loop { start := 0#usize, «end» := i } kept
        mixed (alloc.vec.Vec.new Std.U32)
    let i1 ← self.decodings + 1#usize
    let s1 := alloc.vec.Vec.deref y
    let o ← decode.nearest s kept s1 s.degree
    match o with
    | none => ok (alloc.vec.Vec.new Std.U32, { self with decodings := i1 })
    | some p =>
      let s2 := alloc.vec.Vec.deref p
      let s3 := alloc.vec.Vec.deref self.clear
      let v ← finalization.fitting s2 s3 mixed
      ok (v, { self with decodings := i1 })

/-- [freshet::finalization::{freshet::finalization::Shares}::attempt]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.attempt
  (self : finalization.Shares) (table1 : table.Table)
  (opened : notarization.Opened) (ch : notarization.Challenge)
  (fit : Slice Std.U32) :
  Result ((Option (alloc.vec.Vec Std.U8)) × finalization.Shares)
  := do
  let i := Slice.len fit
  if i < table1.setting.t
  then ok (none, self)
  else
    let i1 ← self.met + 1#usize
    let b ← finalization.Shares.tried { self with met := i1 } fit
    if b
    then ok (none, { self with met := i1 })
    else
      let made ←
        finalization.Shares.sign { self with met := i1 } table1 opened ch fit
      let b1 := core.option.Option.is_none made
      if b1
      then
        let i2 ← table1.setting.degree + 1#usize
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) fit
            { «end» := i2 }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
        let v1 ← alloc.vec.Vec.push self.failed v
        ok (made, { self with failed := v1, met := i1 })
      else ok (made, { self with met := i1 })

/-- [freshet::finalization::{freshet::finalization::Shares}::guess]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.guess_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (a1 : Array Std.U8 64#usize) (t : table.Terms) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec mldsa.verify.PublicKey)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v4 : alloc.vec.Vec Std.U8)
  (i8 : Std.Usize) (opened : notarization.Opened) (ch : notarization.Challenge)
  (points : alloc.vec.Vec Std.U32) (i9 : Std.Usize) (i10 : Std.Usize)
  (i11 : Std.Usize) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.U32) (i16 : Std.Usize) (a2 : Array Std.I32 6#usize)
  (v5 : alloc.vec.Vec Std.U32) (all : Std.Usize) (g : Std.Usize)
  (mixed : alloc.vec.Vec Std.U32) (groups : Std.Usize)
  (within : alloc.vec.Vec (Array Std.Usize 4#usize))
  (self : finalization.Shares) (fit : alloc.vec.Vec Std.U32)
  (made : Option (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow (finalization.Shares × (alloc.vec.Vec Std.U32) × (Option
    (alloc.vec.Vec Std.U8)) × Std.Usize) (finalization.Shares × (alloc.vec.Vec
    Std.U32) × (Option (alloc.vec.Vec Std.U8))))
  := do
  if g > 0#usize
  then
    let b := core.option.Option.is_none made
    if b
    then
      let i17 := alloc.vec.Vec.len fit
      let i18 ← i17 + i11
      let i19 ← all + i13
      if i18 <= i19
      then
        let i20 := alloc.vec.Vec.len within
        let i21 ← groups * i20
        if k < i21
        then
          let i22 ← k / groups
          let i23 ← i22 * finalization.STRIDE
          let i24 := alloc.vec.Vec.len within
          let i25 ← i23 % i24
          let choice ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.Usize 4#usize)) within i25
          let s := alloc.vec.Vec.deref points
          let i26 ← k % groups
          let v6 ← finalization.without s choice g i26 groups
          let s1 := alloc.vec.Vec.deref v6
          let s2 := alloc.vec.Vec.deref mixed
          let (fit1, self1) ←
            finalization.Shares.decode self
              {
                n := i9,
                f := i10,
                t := i11,
                slots := i12,
                degree := i13,
                groups := i14,
                bits := i15,
                span := i16,
                nonce_second := a2,
                inverses := v5
              } s1 s2
          let s3 := alloc.vec.Vec.deref fit1
          let (made1, self2) ←
            finalization.Shares.attempt self1
              {
                setting :=
                  {
                    n := i,
                    f := i1,
                    t := i2,
                    slots := i3,
                    degree := i4,
                    groups := i5,
                    bits := i6,
                    span := i7,
                    nonce_second := a,
                    inverses := v
                  },
                tab := a1,
                terms := t,
                base := v1,
                keys := v2,
                extend := v3,
                bytes := v4,
                entries := i8
              } opened ch s3
          let k1 ← k + 1#usize
          ok (cont (self2, fit1, made1, k1))
        else ok (done (self, fit, made))
      else ok (done (self, fit, made))
    else ok (done (self, fit, made))
  else ok (done (self, fit, made))

/-- [freshet::finalization::{freshet::finalization::Shares}::guess]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.guess_loop
  (self : finalization.Shares) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (a1 : Array Std.U8 64#usize) (t : table.Terms)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec mldsa.verify.PublicKey)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v4 : alloc.vec.Vec Std.U8)
  (i8 : Std.Usize) (opened : notarization.Opened) (ch : notarization.Challenge)
  (points : alloc.vec.Vec Std.U32) (i9 : Std.Usize) (i10 : Std.Usize)
  (i11 : Std.Usize) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.U32) (i16 : Std.Usize) (a2 : Array Std.I32 6#usize)
  (v5 : alloc.vec.Vec Std.U32) (all : Std.Usize) (g : Std.Usize)
  (mixed : alloc.vec.Vec Std.U32) (groups : Std.Usize)
  (within : alloc.vec.Vec (Array Std.Usize 4#usize))
  (fit : alloc.vec.Vec Std.U32) (made : Option (alloc.vec.Vec Std.U8))
  (k : Std.Usize) :
  Result (finalization.Shares × (alloc.vec.Vec Std.U32) × (Option
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (self1, fit1, made1, k1) => finalization.Shares.guess_loop.body i i1
      i2 i3 i4 i5 i6 i7 a v a1 t v1 v2 v3 v4 i8 opened ch points i9 i10 i11 i12
      i13 i14 i15 i16 a2 v5 all g mixed groups within self1 fit1 made1 k1)
    (self, fit, made, k)

/-- [freshet::finalization::{freshet::finalization::Shares}::guess]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.guess
  (self : finalization.Shares) (table1 : table.Table)
  (opened : notarization.Opened) (ch : notarization.Challenge)
  (coins : Array Std.U8 32#usize) (round : Std.U8)
  (points : alloc.vec.Vec Std.U32) :
  Result ((Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))) ×
    finalization.Shares)
  := do
  let all := alloc.vec.Vec.len points
  let i ← all + table1.setting.degree
  let i1 ← i + 1#usize
  let i2 ← 2#usize * table1.setting.t
  let g ← lift (core.num.Usize.saturating_sub i1 i2)
  let v ← finalization.Shares.shown self round
  let s := alloc.vec.Vec.deref v
  let i3 ← 256#usize * table1.setting.groups
  let i4 ← i3 + all
  let draws ← label.private coins self.dig s i4
  let s1 := alloc.vec.Vec.deref draws
  let mixed ← finalization.Shares.mixed self table1.setting s1
  let groups ←
    if g < 2#usize
    then ok all
    else
      do
      let i5 ← all - table1.setting.t
      let i6 ← i5 - 1#usize
      let i7 ← g - 1#usize
      i6 / i7
  let i5 ← all + groups
  let i6 ← i5 - 1#usize
  let i7 ← i6 / groups
  let within ← finalization.choices g i7
  let i8 ← all - g
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      points { «end» := i8 }
  let s3 := alloc.vec.Vec.deref mixed
  let (fit, self1) ← finalization.Shares.decode self table1.setting s2 s3
  let s4 := alloc.vec.Vec.deref fit
  let (made, self2) ← finalization.Shares.attempt self1 table1 opened ch s4
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut points)
  let i9 ← 256#usize * table1.setting.groups
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) draws { start := i9 }
  let s7 ← finalization.shuffle s5 s6
  let points1 := deref_mut_back s7
  let (self3, fit1, made1) ←
    finalization.Shares.guess_loop self2 table1.setting.n table1.setting.f
      table1.setting.t table1.setting.slots table1.setting.degree
      table1.setting.groups table1.setting.bits table1.setting.span
      table1.setting.nonce_second table1.setting.inverses table1.tab
      table1.terms table1.base table1.keys table1.extend table1.bytes
      table1.entries opened ch points1 table1.setting.n table1.setting.f
      table1.setting.t table1.setting.slots table1.setting.degree
      table1.setting.groups table1.setting.bits table1.setting.span
      table1.setting.nonce_second table1.setting.inverses all g mixed groups
      within fit made 0#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch made1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (some (val, fit1), self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32)) residual
    ok (o, self3)

/-- [freshet::finalization::{freshet::finalization::Shares}::outside]: loop body 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.outside_loop0.body
  (fit : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some k =>
    let i ← Slice.index_usize fit k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) left
        i2
    let left1 := index_mut_back false
    ok (cont (iter1, left1))

/-- [freshet::finalization::{freshet::finalization::Shares}::outside]: loop 0:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.outside_loop0
  (iter : core.ops.range.Range Std.Usize) (fit : Slice Std.U32)
  (left : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, left1) => finalization.Shares.outside_loop0.body fit iter1
      left1)
    (iter, left)

/-- [freshet::finalization::{freshet::finalization::Shares}::outside]: loop body 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop_body]
def _root_.freshet.finalization.Shares.outside_loop1.body
  (left : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) left i
    if b
    then
      let i1 ← i + 1#usize
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [freshet::finalization::{freshet::finalization::Shares}::outside]: loop 1:
    Source: 'freshet/src/finalization.rs' -/
@[rust_loop]
def _root_.freshet.finalization.Shares.outside_loop1
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => finalization.Shares.outside_loop1.body left iter1
      out1)
    (iter, out)

/-- [freshet::finalization::{freshet::finalization::Shares}::outside]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.outside
  (self : finalization.Shares) (fit : Slice Std.U32) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let left ← alloc.vec.CloneVec.clone core.clone.CloneBool self.clear
  let i := Slice.len fit
  let left1 ←
    finalization.Shares.outside_loop0 { start := 0#usize, «end» := i } fit left
  let i1 := alloc.vec.Vec.len left1
  finalization.Shares.outside_loop1 { start := 0#usize, «end» := i1 } left1
    (alloc.vec.Vec.new Std.Usize)

/-- [freshet::finalization::{freshet::finalization::Shares}::assemble]:
    Source: 'freshet/src/finalization.rs' -/
def _root_.freshet.finalization.Shares.assemble
  (self : finalization.Shares) (table1 : table.Table)
  (opened : notarization.Opened) (coins : Array Std.U8 32#usize)
  (order : Slice Std.Usize) :
  Result ((Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.Usize))) ×
    finalization.Shares)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 opened.dig
      self.dig
  if b
  then ok (none, self)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 opened.tab
        table1.tab
    if b1
    then ok (none, self)
    else
      let (o, t) ← lock.Tally.open self.tally table1.setting order
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let keys ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 9#usize
            core.clone.CloneU32) val
        let r ← notarization.Opened.challenge opened table1
        match r with
        | core.result.Result.Ok ch =>
          let (points, self1) ←
            finalization.Shares.ranked { self with tally := t } order
          let i := alloc.vec.Vec.len points
          if i = self1.spent
          then ok (none, self1)
          else
            let s := alloc.vec.Vec.deref keys
            let i1 ← table1.setting.degree + 1#usize
            let s1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                Std.U32) points { «end» := i1 }
            let self2 ← finalization.Shares.uncover self1 table1.setting s s1
            let s2 := alloc.vec.Vec.deref points
            let o1 ← finalization.Shares.sign self2 table1 opened ch s2
            match o1 with
            | none =>
              let s3 := alloc.vec.Vec.deref keys
              let s4 := alloc.vec.Vec.deref points
              let self3 ←
                finalization.Shares.uncover self2 table1.setting s3 s4
              let all := alloc.vec.Vec.len points
              let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 points
              let (found, self4) ←
                finalization.Shares.guess self3 table1 opened ch coins 0#u8 v
              let b2 := core.option.Option.is_none found
              let (self5, found1) ←
                if b2
                then
                  if self4.met > self3.met
                  then
                    do
                    let (found2, self6) ←
                      finalization.Shares.guess self4 table1 opened ch coins
                        1#u8 points
                    ok (self6, found2)
                  else ok (self4, found)
                else ok (self4, found)
              match found1 with
              | none => ok (none, { self5 with spent := all })
              | some p =>
                let (signature, fit) := p
                let s5 := alloc.vec.Vec.deref fit
                let v1 ← finalization.Shares.outside self5 s5
                ok (some (signature, v1), self5)
            | some signature =>
              ok (some (signature, alloc.vec.Vec.new Std.Usize), self2)
        | core.result.Result.Err _ => ok (none, { self with tally := t })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.Usize)) residual
        ok (o1, { self with tally := t })

end freshet
