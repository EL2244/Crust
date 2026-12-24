-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealtKey.Types
import Rust.PingoKeys.Models
import Rust.Std.Extra.SortUnstable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- [glaze_helped::dealt::groups::{impl core::ops::drop::Drop for glaze_helped::dealt::groups::Groups}::drop]:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
def _root_.glaze_helped.dealt.groups.Groups.Insts.CoreOpsDropDrop.drop
  (self : dealt.groups.Groups) : Result dealt.groups.Groups := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seeds
  ok { self with seeds := v }

/-- [glaze_helped::dealt::groups::count]: loop body 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.groups.count_loop.body
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some others =>
    let i ← t - 1#usize
    let i1 ← pingo.params.choose i others
    let out1 ← out + i1
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::groups::count]: loop 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.groups.count_loop
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => dealt.groups.count_loop.body t iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::groups::count]:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
def _root_.glaze_helped.dealt.groups.count (t : Std.Usize) (a : Std.Usize) : Result Std.Usize := do
  let i ← a + 1#usize
  dealt.groups.count_loop { start := 0#usize, «end» := i } t 0#usize

/-- [glaze_helped::dealt::groups::list]: loop body 2:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.groups.list_loop0_loop0_loop0.body
  (me : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    if p != me
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
          i
      let i2 ← 1#u32 <<< p
      let i3 ← lift (i1 ||| i2)
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::dealt::groups::list]: loop 2:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.groups.list_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => dealt.groups.list_loop0_loop0_loop0.body me i iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::groups::list]: loop body 1:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.groups.list_loop0_loop0.body
  (t : Std.Usize) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← 1#u32 <<< me
    let others ← lift (i1 ^^^ i2)
    let i3 ← lift (core.num.U32.leading_zeros others)
    let i4 ← 32#u32 - i3
    let i5 ← lift (UScalar.cast .Usize i4)
    let out1 ←
      dealt.groups.list_loop0_loop0_loop0 { start := i5, «end» := t } me out i
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::groups::list]: loop 1:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.groups.list_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => dealt.groups.list_loop0_loop0.body t me iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::groups::list]: loop body 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.groups.list_loop0.body
  (t : Std.Usize) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) («from» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let «to» := alloc.vec.Vec.len out
    let out1 ←
      dealt.groups.list_loop0_loop0 { start := «from», «end» := «to» } t me out
    ok (cont (iter1, out1, «to»))

/-- [glaze_helped::dealt::groups::list]: loop 0:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.groups.list_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec Std.U32) («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, from1) => dealt.groups.list_loop0.body t me iter1 out1
      from1)
    (iter, out, «from»)

/-- [glaze_helped::dealt::groups::list]:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
def _root_.glaze_helped.dealt.groups.list
  (t : Std.Usize) (a : Std.Usize) (me : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) pingo.Abort)
  := do
  let i ← dealt.groups.count t a
  let r ← pingo.memory.space Std.U32 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← 1#u32 <<< me
    let val1 ← alloc.vec.Vec.push val i1
    let out ←
      dealt.groups.list_loop0 { start := 0#usize, «end» := a } t me val1
        0#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← core.slice.Slice.sort_unstable core.cmp.OrdU32 s
    let out1 := deref_mut_back s1
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::groups::{glaze_helped::dealt::groups::Groups}::new]:
    Source: 'glaze/helped/src/dealt/groups.rs' -/
def _root_.glaze_helped.dealt.groups.Groups.new
  (set : Slice Std.Usize) (me : Std.Usize) (a : Std.Usize)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (core.result.Result dealt.groups.Groups pingo.Abort)
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
  let i := Slice.len set
  if i > 31#usize
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let i1 := Slice.len set
    if me >= i1
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      if a = 0#usize
      then ok (core.result.Result.Err pingo.Abort.Refused)
      else
        let i2 := Slice.len set
        if a >= i2
        then ok (core.result.Result.Err pingo.Abort.Refused)
        else
          let i3 := Slice.len set
          let r ← dealt.groups.list i3 a me
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i4 := alloc.vec.Vec.len val
            let i5 := alloc.vec.Vec.len seeds
            if i4 = i5
            then
              ok (core.result.Result.Ok
                { set := v, me, a, groups := val, seeds })
            else ok (core.result.Result.Err pingo.Abort.Refused)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dealt.groups.Groups (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::key::dealt::{glaze_helped::key::dealt::Key}::group]:
    Source: 'glaze/helped/src/key/dealt.rs' -/
def _root_.glaze_helped.key.dealt.Key.impl.group
  (self : key.dealt.Key) : Result (alloc.sync.Arc key.Group) := do
  ok self.group

/-- [glaze_helped::key::dealt::index]: loop body 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.dealt.index_loop.body
  (list : Slice Std.U32) (group : Std.U32) (low : Std.Usize) (high : Std.Usize)
  :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i ← high - low
  if i > 1#usize
  then
    let i1 ← low + high
    let middle ← i1 / 2#usize
    let i2 ← Slice.index_usize list middle
    if i2 <= group
    then ok (cont (middle, high))
    else ok (cont (low, middle))
  else ok (done low)

/-- [glaze_helped::key::dealt::index]: loop 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.dealt.index_loop
  (list : Slice Std.U32) (group : Std.U32) (low : Std.Usize) (high : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => key.dealt.index_loop.body list group low1 high1)
    (low, high)

/-- [glaze_helped::key::dealt::index]:
    Source: 'glaze/helped/src/key/dealt.rs' -/
def _root_.glaze_helped.key.dealt.index
  (list : Slice Std.U32) (group : Std.U32) : Result Std.Usize := do
  let high := Slice.len list
  key.dealt.index_loop list group 0#usize high

/-- [glaze_helped::key::dealt::spread]: loop body 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.dealt.spread_loop.body
  (seed : Slice Std.U8) (others : Std.U32) (me : Std.U32)
  (list : Slice Std.U32) (roots : Slice mldsa.keccak.Xof) (some1 : Std.U32) :
  Result (ControlFlow ((Slice mldsa.keccak.Xof) × Std.U32) (Slice
    mldsa.keccak.Xof))
  := do
  if some1 != 0#u32
  then
    let i ← lift (some1 ||| me)
    let i1 ← key.dealt.index list i
    let (x, index_mut_back) ← Slice.index_mut_usize roots i1
    let x1 ← mldsa.keccak.Xof.absorb x seed
    let i2 ← some1 - 1#u32
    let some2 ← lift (i2 &&& others)
    let s := index_mut_back x1
    ok (cont (s, some2))
  else ok (done roots)

/-- [glaze_helped::key::dealt::spread]: loop 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.dealt.spread_loop
  (seed : Slice Std.U8) (others : Std.U32) (me : Std.U32)
  (list : Slice Std.U32) (roots : Slice mldsa.keccak.Xof) (some1 : Std.U32) :
  Result (Slice mldsa.keccak.Xof)
  := do
  loop
    (fun (roots1, some2) => key.dealt.spread_loop.body seed others me list
      roots1 some2)
    (roots, some1)

/-- [glaze_helped::key::dealt::spread]:
    Source: 'glaze/helped/src/key/dealt.rs' -/
def _root_.glaze_helped.key.dealt.spread
  (seed : Slice Std.U8) (others : Std.U32) (me : Std.U32)
  (list : Slice Std.U32) (roots : Slice mldsa.keccak.Xof) :
  Result (Slice mldsa.keccak.Xof)
  := do
  let roots1 ← key.dealt.spread_loop seed others me list roots others
  let i ← key.dealt.index list me
  let (x, index_mut_back) ← Slice.index_mut_usize roots1 i
  let x1 ← mldsa.keccak.Xof.absorb x seed
  ok (index_mut_back x1)

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::group_seeds]: loop body 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.dealt.Store.group_seeds_loop0.body
  (list : Slice Std.U32) (g : alloc.sync.Arc key.Group)
  (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof)) (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done roots)
  | some m =>
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i ← Slice.index_usize list m
    let i1 ← lift (UScalar.cast .U64 i)
    let x ← pingo.ramp.root g1.sid i1
    let roots1 ← alloc.vec.Vec.push roots x
    ok (cont (iter1, roots1))

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::group_seeds]: loop 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.dealt.Store.group_seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U32)
  (g : alloc.sync.Arc key.Group) (roots : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (alloc.vec.Vec mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, roots1) => key.dealt.Store.group_seeds_loop0.body list g iter1
      roots1)
    (iter, roots)

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::group_seeds]: loop body 1:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.dealt.Store.group_seeds_loop1.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (list : Slice Std.U32) (me : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof)) (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done roots)
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i, «end» := i2 }
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← lift (i4 ^^^ me)
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut roots)
    let s2 ← key.dealt.spread s i5 me list s1
    let roots1 := deref_mut_back s2
    ok (cont (iter1, roots1))

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::group_seeds]: loop 1:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.dealt.Store.group_seeds_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U8) (list : Slice Std.U32) (me : Std.U32)
  (roots : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (alloc.vec.Vec mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, roots1) => key.dealt.Store.group_seeds_loop1.body v v1 list me
      iter1 roots1)
    (iter, roots)

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::group_seeds]: loop body 2:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.dealt.Store.group_seeds_loop2.body
  (list : Slice Std.U32) (g : alloc.sync.Arc key.Group)
  (roots : alloc.vec.Vec mldsa.keccak.Xof)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Xof) roots m
    let x1 ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone x
    let a ← mldsa.keccak.Xof.digest64 x1
    let root ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i ← Slice.index_usize list m
    let i1 ← lift (UScalar.cast .U64 i)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let a2 ← key.seed_of g1.kid i1 a1
    let out1 ← alloc.vec.Vec.push out a2
    ok (cont (iter1, out1))

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::group_seeds]: loop 2:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.dealt.Store.group_seeds_loop2
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U32)
  (g : alloc.sync.Arc key.Group) (roots : alloc.vec.Vec mldsa.keccak.Xof)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => key.dealt.Store.group_seeds_loop2.body list g roots
      iter1 out1)
    (iter, out)

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::group_seeds]:
    Source: 'glaze/helped/src/key/dealt.rs' -/
def _root_.glaze_helped.key.dealt.Store.group_seeds
  (self : key.Store) (list : Slice Std.U32) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize))
    pingo.Abort)
  := do
  let me ← 1#u32 <<< self.party
  let i := Slice.len list
  let r ← pingo.memory.space mldsa.keccak.Xof i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len list
    let roots ←
      key.dealt.Store.group_seeds_loop0 { start := 0#usize, «end» := i1 } list
        self.group val
    let i2 := alloc.vec.Vec.len self.held
    let roots1 ←
      key.dealt.Store.group_seeds_loop1 { start := 0#usize, «end» := i2 }
        self.held self.seeds list me roots
    let i3 := Slice.len list
    let r1 ← pingo.memory.space (Array Std.U8 32#usize) i3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i4 := Slice.len list
      let out ←
        key.dealt.Store.group_seeds_loop2 { start := 0#usize, «end» := i4 }
          list self.group roots1 val1
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.U8 32#usize)) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U8 32#usize)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::dealt_key]: loop body 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.dealt.Store.dealt_key_loop.body
  (iter : core.ops.range.Range Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some p => let set1 ← alloc.vec.Vec.push set p
              ok (cont (iter1, set1))

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::dealt_key]: loop 0:
    Source: 'glaze/helped/src/key/dealt.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.dealt.Store.dealt_key_loop
  (iter : core.ops.range.Range Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, set1) => key.dealt.Store.dealt_key_loop.body iter1 set1)
    (iter, set)

/-- [glaze_helped::key::dealt::{glaze_helped::key::Store}::dealt_key]:
    Source: 'glaze/helped/src/key/dealt.rs' -/
def _root_.glaze_helped.key.dealt.Store.dealt_key
  (self : key.Store) :
  Result (core.result.Result key.dealt.Key pingo.Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let r ← rows.Plan.impl.row g.plan
  if r.dealt
  then
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let s := alloc.vec.Vec.deref self.held
    let s1 := alloc.vec.Vec.deref self.seeds
    let g3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g4 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g5 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← rows.Plan.all g5.plan
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let r1 ←
      pieces.Laws.draw g3.laws g4.plan
        { sid := g1.sid, salt := g2.salt, groups := s, seeds := s1 } 
        self.party s2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if val.good
      then
        let g6 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
        let z ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
            (alloc.vec.Vec (Array Std.I64 256#usize))))) val.shares 0#usize
        let (v, _) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
            (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)))
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)))) z
        let s3 := alloc.vec.Vec.deref v
        let z1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
            (alloc.vec.Vec (Array Std.I64 256#usize))))) val.shares 0#usize
        let (_, v1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
            (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)))
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)))) z1
        let s4 := alloc.vec.Vec.deref v1
        let r2 ← key.Turn.new g6 s3 s4
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let g7 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
          let g8 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
          let a ← rows.Plan.impl.receivers g8.plan
          let set ←
            key.dealt.Store.dealt_key_loop
              { start := 0#usize, «end» := g7.d.row.n } (alloc.vec.Vec.new
              Std.Usize)
          let r3 ← dealt.groups.list g7.d.row.n a self.party
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s5 := alloc.vec.Vec.deref val2
            let r4 ← key.dealt.Store.group_seeds self s5
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s6 := alloc.vec.Vec.deref set
              let r5 ← dealt.groups.Groups.new s6 self.party a val3
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let a1 ←
                  alloc.sync.Arc.Insts.CoreCloneClone.clone
                    alloc.alloc.Global.Insts.CoreAllocAllocatorClone 
                    self.group
                let g9 ←
                  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                    self.group
                let t ← key.dealt.steering g9
                ok (core.result.Result.Ok
                  { group := a1, steering := t, groups := val4, turn := val1 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.dealt.Key (core.convert.FromSame pingo.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.dealt.Key (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.dealt.Key (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.dealt.Key (core.convert.FromSame pingo.Abort) residual
      else ok (core.result.Result.Err pingo.Abort.Own)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.dealt.Key (core.convert.FromSame pingo.Abort) residual
  else ok (core.result.Result.Err pingo.Abort.Refused)

end glaze_helped
