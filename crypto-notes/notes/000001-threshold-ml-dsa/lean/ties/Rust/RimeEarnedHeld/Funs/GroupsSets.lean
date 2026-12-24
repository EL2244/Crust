-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.Picks
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::sets::gcd]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.gcd (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if b = 0#usize
  then ok a
  else let i ← a % b
       groups.sets.gcd b i
partial_fixpoint

/-- [rime_earned::groups::sets::choose]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.choose_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← n - i
    let i2 ← out * i1
    let i3 ← i + 1#usize
    let out1 ← i2 / i3
    ok (cont (iter1, out1))

/-- [rime_earned::groups::sets::choose]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.choose_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => groups.sets.choose_loop.body n iter1 out1)
    (iter, out)

/-- [rime_earned::groups::sets::choose]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.choose (n : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let out ← lift (UScalar.cast_fromBool .Usize (k <= n))
  let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize k n
  groups.sets.choose_loop { start := 0#usize, «end» := i } n out

/-- [rime_earned::groups::sets::all]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.all (n : Std.Usize) : Result Std.U32 := do
  let i ← 1#u32 <<< n
  i - 1#u32

/-- [rime_earned::groups::sets::members]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.members_loop.body
  (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← set >>> i
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::groups::sets::members]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.members_loop
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => groups.sets.members_loop.body set iter1 out1)
    (iter, out)

/-- [rime_earned::groups::sets::members]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.members
  (set : Std.U32) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← core.num.U32.count_ones set
  let i1 ← lift (UScalar.cast .Usize i)
  let out := alloc.vec.Vec.with_capacity Std.Usize i1
  groups.sets.members_loop { start := 0#usize, «end» := 32#usize } set out

/-- [rime_earned::groups::sets::rank]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.rank_loop.body
  (subset : Std.U32) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (need : Std.Usize) (out : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    if need > 0#usize
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all x
      let i1 ← subset >>> i
      let i2 ← lift (i1 &&& 1#u32)
      if i2 = 1#u32
      then let need1 ← need - 1#usize
           ok (cont (iter1, need1, out))
      else
        if need > 0#usize
        then
          let i3 := alloc.vec.Vec.len all
          let i4 ← i3 - x
          let i5 ← i4 - 1#usize
          let i6 ← need - 1#usize
          let i7 ← groups.sets.choose i5 i6
          let out1 ← out + i7
          ok (cont (iter1, need, out1))
        else ok (cont (iter1, need, out))
    else
      if need > 0#usize
      then
        let i := alloc.vec.Vec.len all
        let i1 ← i - x
        let i2 ← i1 - 1#usize
        let i3 ← need - 1#usize
        let i4 ← groups.sets.choose i2 i3
        let out1 ← out + i4
        ok (cont (iter1, need, out1))
      else ok (cont (iter1, need, out))

/-- [rime_earned::groups::sets::rank]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.rank_loop
  (iter : core.ops.range.Range Std.Usize) (subset : Std.U32)
  (all : alloc.vec.Vec Std.Usize) (need : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, need1, out1) => groups.sets.rank_loop.body subset all iter1
      need1 out1)
    (iter, need, out)

/-- [rime_earned::groups::sets::rank]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.rank
  (set : Std.U32) (subset : Std.U32) : Result Std.Usize := do
  let all ← groups.sets.members set
  let i ← core.num.U32.count_ones subset
  let need ← lift (UScalar.cast .Usize i)
  let i1 := alloc.vec.Vec.len all
  groups.sets.rank_loop { start := 0#usize, «end» := i1 } subset all need
    0#usize

/-- [rime_earned::groups::sets::picked]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.picked_loop.body
  (list : Slice Std.Usize) (pick1 : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some a =>
    let i ← Slice.index_usize pick1 a
    let i1 ← Slice.index_usize list i
    let i2 ← 1#u32 <<< i1
    let set1 ← lift (set ||| i2)
    ok (cont (iter1, set1))

/-- [rime_earned::groups::sets::picked]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.picked_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (pick1 : Slice Std.Usize) (set : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, set1) => groups.sets.picked_loop.body list pick1 iter1 set1)
    (iter, set)

/-- [rime_earned::groups::sets::picked]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.picked
  (list : Slice Std.Usize) (pick1 : Slice Std.Usize) : Result Std.U32 := do
  let i := Slice.len pick1
  groups.sets.picked_loop { start := 0#usize, «end» := i } list pick1 0#u32

/-- [rime_earned::groups::sets::subsets]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.subsets_loop.body
  (list : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U32)
  (pick1 : alloc.vec.Vec Std.Usize) (more : Bool) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) ×
    Bool) (alloc.vec.Vec Std.U32))
  := do
  if more
  then
    let s := alloc.vec.Vec.deref list
    let s1 := alloc.vec.Vec.deref pick1
    let i ← groups.sets.picked s s1
    let out1 ← alloc.vec.Vec.push out i
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pick1)
    let i1 := alloc.vec.Vec.len list
    let (more1, s3) ← picks.next s2 i1
    let pick2 := deref_mut_back s3
    ok (cont (out1, pick2, more1))
  else ok (done out)

/-- [rime_earned::groups::sets::subsets]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.subsets_loop
  (list : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U32)
  (pick1 : alloc.vec.Vec Std.Usize) (more : Bool) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (out1, pick2, more1) => groups.sets.subsets_loop.body list out1 pick2
      more1)
    (out, pick1, more)

/-- [rime_earned::groups::sets::subsets]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.subsets
  (set : Std.U32) (k : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let list ← groups.sets.members set
  let i := alloc.vec.Vec.len list
  let i1 ← groups.sets.choose i k
  let out := alloc.vec.Vec.with_capacity Std.U32 i1
  let pick1 ← picks.first k
  let i2 := alloc.vec.Vec.len list
  groups.sets.subsets_loop list out pick1 (k <= i2)

/-- [rime_earned::groups::sets::lowest]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.lowest_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) (left : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let i ← core.num.U32.wrapping_neg left
    let i1 ← lift (left &&& i)
    let out1 ← lift (out ||| i1)
    let i2 ← lift (core.num.U32.wrapping_sub left 1#u32)
    let left1 ← lift (left &&& i2)
    ok (cont (iter1, out1, left1))

/-- [rime_earned::groups::sets::lowest]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.lowest_loop
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) (left : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1, left1) => groups.sets.lowest_loop.body iter1 out1 left1)
    (iter, out, left)

/-- [rime_earned::groups::sets::lowest]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.lowest
  (set : Std.U32) (count : Std.Usize) : Result (Option Std.U32) := do
  let out ←
    groups.sets.lowest_loop { start := 0#usize, «end» := count } 0#u32 set
  let i ← core.num.U32.count_ones out
  let i1 ← lift (UScalar.cast .Usize i)
  if i1 = count
  then ok (some out)
  else ok none

/-- [rime_earned::groups::sets::windows]: loop body 1:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.windows_loop0_loop0.body
  (list : alloc.vec.Vec Std.Usize) (z : Std.Usize) (step : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (run : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some x =>
    let i ← w * step
    let i1 ← i + x
    let i2 ← i1 % z
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i2
    let i4 ← 1#u32 <<< i3
    let run1 ← lift (run ||| i4)
    ok (cont (iter1, run1))

/-- [rime_earned::groups::sets::windows]: loop 1:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.windows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.Usize)
  (z : Std.Usize) (step : Std.Usize) (w : Std.Usize) (run : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, run1) => groups.sets.windows_loop0_loop0.body list z step w
      iter1 run1)
    (iter, run)

/-- [rime_earned::groups::sets::windows]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.windows_loop0.body
  (h : Std.Usize) (list : alloc.vec.Vec Std.Usize) (z : Std.Usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let run ←
      groups.sets.windows_loop0_loop0 { start := 0#usize, «end» := h } list z
        step w 0#u32
    let out1 ← alloc.vec.Vec.push out run
    ok (cont (iter1, out1))

/-- [rime_earned::groups::sets::windows]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.windows_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Std.Usize)
  (list : alloc.vec.Vec Std.Usize) (z : Std.Usize) (step : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => groups.sets.windows_loop0.body h list z step iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::sets::windows]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.windows
  (set : Std.U32) (h : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let list ← groups.sets.members set
  let z := alloc.vec.Vec.len list
  if z <= h
  then
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ set ] : Array Std.U32
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  else
    let step ← groups.sets.gcd z h
    let i ← z / step
    let out := alloc.vec.Vec.with_capacity Std.U32 i
    let i1 ← z / step
    groups.sets.windows_loop0 { start := 0#usize, «end» := i1 } h list z step
      out

/-- [rime_earned::groups::sets::first_with]: loop body 2:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.first_with_loop0_loop0_loop0.body
  (both : Std.U32) (list : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some back =>
    let i := alloc.vec.Vec.len list
    let i1 ← i - 1#usize
    let i2 ← i1 - back
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) list
        i2
    let i4 ← lift (i3 &&& both)
    if i4 = both
    then
      let i5 := alloc.vec.Vec.len list
      let i6 ← i5 - 1#usize
      let i7 ← i6 - back
      let found1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          list i7
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [rime_earned::groups::sets::first_with]: loop 2:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.first_with_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (both : Std.U32)
  (list : alloc.vec.Vec Std.U32) (found : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, found1) => groups.sets.first_with_loop0_loop0_loop0.body both
      list iter1 found1)
    (iter, found)

/-- [rime_earned::groups::sets::first_with]: loop body 1:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.first_with_loop0_loop0.body
  (h : Std.Usize) (z : Std.Usize) (both : Std.U32) (below : Std.U32)
  (between : Std.U32) (above : Std.U32) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (best : Option (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Std.U32 ×
    Std.U32))) (Option (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some b =>
    let o1 ← groups.sets.lowest below a
    let o2 ← groups.sets.lowest between b
    let i ← z - 2#usize
    let i1 ← i - a
    let i2 ← i1 - b
    let o3 ← groups.sets.lowest above i2
    match o1 with
    | none => ok (cont (iter1, best))
    | some x =>
      match o2 with
      | none => ok (cont (iter1, best))
      | some y =>
        match o3 with
        | none => ok (cont (iter1, best))
        | some w =>
          let i3 ← lift (both ||| x)
          let i4 ← lift (i3 ||| y)
          let set ← lift (i4 ||| w)
          let list ← groups.sets.windows set h
          let i5 := alloc.vec.Vec.len list
          let found ←
            groups.sets.first_with_loop0_loop0_loop0
              { start := 0#usize, «end» := i5 } both list 0#u32
          let (best1, earlier) ←
            match best with
            | none => ok (none, true)
            | some p =>
              do
              let (other, _) := p
              let i6 ← lift (set ^^^ other)
              let i7 ← core.num.U32.trailing_zeros i6
              let i8 ← set >>> i7
              let i9 ← lift (i8 &&& 1#u32)
              ok (best, decide (i9 = 1#u32))
          if found != 0#u32
          then
            if earlier
            then ok (cont (iter1, some (set, found)))
            else ok (cont (iter1, best1))
          else ok (cont (iter1, best1))

/-- [rime_earned::groups::sets::first_with]: loop 1:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.first_with_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Std.Usize) (z : Std.Usize)
  (both : Std.U32) (below : Std.U32) (between : Std.U32) (above : Std.U32)
  (best : Option (Std.U32 × Std.U32)) (a : Std.Usize) :
  Result (Option (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, best1) => groups.sets.first_with_loop0_loop0.body h z both
      below between above a iter1 best1)
    (iter, best)

/-- [rime_earned::groups::sets::first_with]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.first_with_loop0.body
  (h : Std.Usize) (z : Std.Usize) (both : Std.U32) (below : Std.U32)
  (between : Std.U32) (above : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (best : Option (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Std.U32 ×
    Std.U32))) (Option (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some a =>
    let i ← z - 1#usize
    let i1 ← i - a
    let best1 ←
      groups.sets.first_with_loop0_loop0 { start := 0#usize, «end» := i1 } h z
        both below between above best a
    ok (cont (iter1, best1))

/-- [rime_earned::groups::sets::first_with]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.first_with_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Std.Usize) (z : Std.Usize)
  (both : Std.U32) (below : Std.U32) (between : Std.U32) (above : Std.U32)
  (best : Option (Std.U32 × Std.U32)) :
  Result (Option (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, best1) => groups.sets.first_with_loop0.body h z both below
      between above iter1 best1)
    (iter, best)

/-- [rime_earned::groups::sets::first_with]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.first_with
  (n : Std.Usize) (h : Std.Usize) (z : Std.Usize) (i : Std.Usize)
  (j : Std.Usize) :
  Result (Option (Std.U32 × Std.U32))
  := do
  let low ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i j
  let high ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i j
  let i1 ← 1#u32 <<< i
  let i2 ← 1#u32 <<< j
  let both ← lift (i1 ||| i2)
  let below ← groups.sets.all low
  let i3 ← groups.sets.all high
  let i4 ← low + 1#usize
  let i5 ← groups.sets.all i4
  let between ← lift (i3 ^^^ i5)
  let i6 ← groups.sets.all n
  let i7 ← high + 1#usize
  let i8 ← groups.sets.all i7
  let above ← lift (i6 ^^^ i8)
  let i9 ← z - 1#usize
  groups.sets.first_with_loop0 { start := 0#usize, «end» := i9 } h z both below
    between above none

/-- [rime_earned::groups::sets::holders]: loop body 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.sets.holders_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i1 ← 1#u32 <<< i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out x
    let i3 ← lift (i2 ||| i1)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [rime_earned::groups::sets::holders]: loop 0:
    Source: 'rime-earned/src/groups/sets.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.sets.holders_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => groups.sets.holders_loop.body i iter1 out1)
    (iter, out)

/-- [rime_earned::groups::sets::holders]:
    Source: 'rime-earned/src/groups/sets.rs' -/
def _root_.rime_earned.groups.sets.holders
  (n : Std.Usize) (h : Std.Usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i1 ← groups.sets.all n
  let i2 ← 1#u32 <<< i
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← h - 1#usize
  let out ← groups.sets.subsets i3 i4
  let i5 := alloc.vec.Vec.len out
  groups.sets.holders_loop { start := 0#usize, «end» := i5 } i out

end rime_earned
