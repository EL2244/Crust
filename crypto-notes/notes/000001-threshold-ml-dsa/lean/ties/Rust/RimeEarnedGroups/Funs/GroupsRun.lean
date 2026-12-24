-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedGroups.Types
import Rust.RimeEarnedGroups.Funs.GroupsDeal
import Rust.RimeEarnedGroups.Funs.GroupsDescribe
import Rust.RimeEarnedGroups.Funs.GroupsPoints
import Rust.RimeEarnedGroups.Funs.GroupsPublic
import Rust.RimeEarnedGroups.Funs.GroupsStore
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::run::RUNS]
    Source: 'rime-earned/src/groups/run.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.run.RUNS : Result Std.U32 := 1#u32 <<< 20#i32

/-- [rime_earned::groups::run::{rime_earned::groups::run::Certified}::kid]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.Certified.impl.kid
  (self : groups.run.Certified) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [rime_earned::groups::run::{rime_earned::groups::run::Certified}::party]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.Certified.party
  (self : groups.run.Certified) : Result Std.U16 := do
  ok self.i

/-- [rime_earned::groups::run::{rime_earned::groups::run::Certified}::string]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.Certified.impl.string
  (self : groups.run.Certified) (host_key : Array Std.U8 32#usize) :
  Result (core.result.Result groups.run.Kept Abort)
  := do
  let a := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice host_key)
  let s1 ← lift (Array.to_slice a)
  let b ← capped.wipe.same s s1
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let v := self.string
    let i := alloc.vec.Vec.len v
    let i1 ← i + groups.store.SEAL
    let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
    let out ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let s2 := alloc.vec.Vec.deref v
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    let v3 ← groups.store.seal host_key groups.public.OF_RUN v2
    ok (core.result.Result.Ok v3)

/-- [rime_earned::groups::run::{rime_earned::groups::run::Certified}::release]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.Certified.release
  (self : groups.run.Certified) : Result (alloc.vec.Vec Std.U8) := do
  ok self.message

/-- [rime_earned::groups::run::{rime_earned::groups::run::Kept}::bytes]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.Kept.bytes
  (self : groups.run.Kept) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [rime_earned::groups::run::dealers]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.dealers_loop.body
  (n : Std.Usize) (held : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Slice.index_usize held x
    let i1 ← groups.public.dealer n i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [rime_earned::groups::run::dealers]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.dealers_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (held : Slice Std.U32) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => groups.run.dealers_loop.body n held iter1 out1)
    (iter, out)

/-- [rime_earned::groups::run::dealers]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.dealers
  (n : Std.Usize) (held : Slice Std.U32) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len held
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len held
  groups.run.dealers_loop { start := 0#usize, «end» := i1 } n held out

/-- [rime_earned::groups::run::dealt_by]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.dealt_by_loop.body
  (dealers : Slice Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Slice.index_usize dealers x
    if i = j
    then let out1 ← alloc.vec.Vec.push out x
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::groups::run::dealt_by]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.dealt_by_loop
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.Usize)
  (j : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => groups.run.dealt_by_loop.body dealers j iter1 out1)
    (iter, out)

/-- [rime_earned::groups::run::dealt_by]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.dealt_by
  (dealers : Slice Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len dealers
  groups.run.dealt_by_loop { start := 0#usize, «end» := i } dealers j
    (alloc.vec.Vec.new Std.Usize)

/-- [rime_earned::groups::run::held_by]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.held_by_loop.body
  (held : Slice Std.U32) (places : Slice Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize places a
    let i1 ← Slice.index_usize held i
    let i2 ← i1 >>> j
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ← Slice.index_usize places a
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::groups::run::held_by]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.held_by_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice Std.U32)
  (places : Slice Std.Usize) (j : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => groups.run.held_by_loop.body held places j iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::run::held_by]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.held_by
  (held : Slice Std.U32) (places : Slice Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len places
  groups.run.held_by_loop { start := 0#usize, «end» := i } held places j
    (alloc.vec.Vec.new Std.Usize)

/-- [rime_earned::groups::run::cover]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.cover_loop.body
  («from» : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some b =>
    let i ← Slice.index_usize «from» b
    let i1 ← Slice.index_usize «to» b
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update «to» b i2
    ok (cont (iter1, s))

/-- [rime_earned::groups::run::cover]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.cover_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U8)
  («from» : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, to1) => groups.run.cover_loop.body «from» iter1 to1)
    (iter, «to»)

/-- [rime_earned::groups::run::cover]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.cover
  («to» : Slice Std.U8) («from» : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len «to»
  groups.run.cover_loop { start := 0#usize, «end» := i } «to» «from»

/-- [rime_earned::groups::run::stream]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.stream
  (x : mldsa.keccak.Xof) (len : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← mldsa.keccak.Xof.finish x
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let v1 := deref_mut_back s2
  ok v1

/-- [rime_earned::groups::run::absorb_sums]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.absorb_sums_loop.body
  (sums : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (bytes : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some c =>
    let i ← 4#usize * c
    let i1 ← 4#usize * c
    let i2 ← i1 + 4#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i2 }
    let i3 ← c / 256#usize
    let i4 ← c % 256#usize
    let a ← Slice.index_usize sums i3
    let i5 ← Array.index_usize a i4
    let i6 ← lift (IScalar.hcast .U32 i5)
    let a1 ← lift (core.num.U32.to_le_bytes i6)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v := index_mut_back s2
    ok (cont (iter1, v))

/-- [rime_earned::groups::run::absorb_sums]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.absorb_sums_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I32 256#usize))
  (bytes : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bytes1) => groups.run.absorb_sums_loop.body sums iter1 bytes1)
    (iter, bytes)

/-- [rime_earned::groups::run::absorb_sums]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.absorb_sums
  (x : mldsa.keccak.Xof) (sums : Slice (Array Std.I32 256#usize)) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len sums
  let i1 ← 1024#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let bytes ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len sums
  let i3 ← 256#usize * i2
  let bytes1 ←
    groups.run.absorb_sums_loop { start := 0#usize, «end» := i3 } sums bytes
  let s := alloc.vec.Vec.deref bytes1
  mldsa.keccak.Xof.absorb x s

/-- [rime_earned::groups::run::differ]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.differ_loop.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (any : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some c =>
    let i ← c / 256#usize
    let i1 ← c % 256#usize
    let a1 ← Slice.index_usize a i
    let i2 ← Array.index_usize a1 i1
    let i3 ← c / 256#usize
    let i4 ← c % 256#usize
    let a2 ← Slice.index_usize b i3
    let i5 ← Array.index_usize a2 i4
    let i6 ← lift (i2 ^^^ i5)
    let any1 ← lift (any ||| i6)
    ok (cont (iter1, any1))

/-- [rime_earned::groups::run::differ]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.differ_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (any : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, any1) => groups.run.differ_loop.body a b iter1 any1)
    (iter, any)

/-- [rime_earned::groups::run::differ]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.differ
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result Std.I32
  := do
  let i := Slice.len a
  let i1 ← 256#usize * i
  groups.run.differ_loop { start := 0#usize, «end» := i1 } a b 0#i32

/-- [rime_earned::groups::run::add_all]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.add_all_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize)) (up : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × Bool) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some r =>
    if up
    then
      let (a, index_mut_back) ← Slice.index_mut_usize «to» r
      let a1 ← Slice.index_usize x r
      let a2 ← mldsa.ring.add_assign a a1
      let s := index_mut_back a2
      ok (cont (iter1, s, true))
    else
      let (a, index_mut_back) ← Slice.index_mut_usize «to» r
      let a1 ← Slice.index_usize x r
      let a2 ← mldsa.ring.sub_assign a a1
      let s := index_mut_back a2
      ok (cont (iter1, s, false))

/-- [rime_earned::groups::run::add_all]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.add_all_loop
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array Std.U32 256#usize))
  (x : Slice (Array Std.U32 256#usize)) (up : Bool) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, to1, up1) => groups.run.add_all_loop.body x iter1 to1 up1)
    (iter, «to», up)

/-- [rime_earned::groups::run::add_all]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.add_all
  («to» : Slice (Array Std.U32 256#usize))
  (x : Slice (Array Std.U32 256#usize)) (up : Bool) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len «to»
  groups.run.add_all_loop { start := 0#usize, «end» := i } «to» x up

/-- [rime_earned::groups::run::total]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.total_loop.body
  (list : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a =>
    let v ← Slice.index_usize list a
    let i := alloc.vec.Vec.len v
    let sum1 ← sum + i
    ok (cont (iter1, sum1))

/-- [rime_earned::groups::run::total]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.total_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice (alloc.vec.Vec Std.U8))
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => groups.run.total_loop.body list iter1 sum1)
    (iter, sum)

/-- [rime_earned::groups::run::total]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.total
  (list : Slice (alloc.vec.Vec Std.U8)) : Result Std.Usize := do
  let i := Slice.len list
  groups.run.total_loop { start := 0#usize, «end» := i } list 0#usize

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::n]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.n (self : groups.run.KeyGen) : Result Std.Usize := do
  groups.class.Class.n self.d.class

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::draw]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.draw
  (N : Std.Usize) (self : groups.run.KeyGen) (kind : Std.U8) (x : Std.Usize) :
  Result (capped.wipe.Wiped (Array Std.U8 N))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 100#u8, 114#u8, 97#u8, 119#u8 ]))
  let x1 ← groups.draw.hk s
  let a := self.run
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let x3 ← mldsa.keccak.Xof.with x2 s2
  let i ← lift (UScalar.cast .U32 x)
  let a1 ← lift (core.num.U32.to_le_bytes i)
  let s3 ← lift (Array.to_slice a1)
  let x4 ← mldsa.keccak.Xof.with x3 s3
  groups.public.secret N x4

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::other]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.other
  (self : groups.run.KeyGen) (a : Std.Usize) : Result Std.Usize := do
  let i ← lift (core.convert.num.FromUsizeBool.from (a >= self.i))
  a + i

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::pair]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.pair
  (self : groups.run.KeyGen) (a : Std.Usize) : Result Std.U32 := do
  let i ← 1#u32 <<< self.i
  let i1 ← groups.run.KeyGen.other self a
  let i2 ← 1#u32 <<< i1
  ok (i ||| i2)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::more]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.more
  (self : groups.run.KeyGen) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  let a ← groups.public.number self.i
  let s ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s
  let a1 := self.run
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let x2 ← mldsa.keccak.Xof.absorb x1 s1
  let a2 := self.kem
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let x3 ← mldsa.keccak.Xof.absorb x2 s2
  let a3 := self.identity
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
  let x4 ← mldsa.keccak.Xof.absorb x3 s3
  let a4 := self.hedge
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
  let x5 ← mldsa.keccak.Xof.absorb x4 s4
  let s5 ← lift (Array.to_slice self.own)
  let x6 ← mldsa.keccak.Xof.absorb x5 s5
  let s6 ← lift (Array.to_slice self.sid)
  let x7 ← mldsa.keccak.Xof.absorb x6 s6
  let s7 ← lift (Array.to_slice self.salt)
  let x8 ← mldsa.keccak.Xof.absorb x7 s7
  let s8 ← lift (Array.to_slice self.rho)
  let x9 ← mldsa.keccak.Xof.absorb x8 s8
  let s9 := alloc.vec.Vec.deref self.listed
  let x10 ← mldsa.keccak.Xof.absorb x9 s9
  let v := self.opening
  let s10 := alloc.vec.Vec.deref v
  mldsa.keccak.Xof.absorb x10 s10

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::waiting]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.waiting_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v a
    let s ← lift (Array.to_slice a1)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::waiting]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.waiting_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.run.KeyGen.waiting_loop0.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::waiting]: loop body 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.waiting_loop1.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v a
    let s ← lift (Array.to_slice a1)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::waiting]: loop 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.waiting_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.run.KeyGen.waiting_loop1.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::waiting]: loop body 2:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.waiting_loop2.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let a1 ← lift (core.num.U32.to_le_bytes i2)
    let s ← lift (Array.to_slice a1)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::waiting]: loop 2:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.waiting_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.run.KeyGen.waiting_loop2.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::waiting]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.waiting
  (self : groups.run.KeyGen) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 103#u8, 117#u8, 97#u8, 114#u8, 100#u8 ]))
  let x ← groups.draw.hk s
  let v := self.roots
  let i := alloc.vec.Vec.len v
  let x1 ← groups.run.KeyGen.waiting_loop0 { start := 0#usize, «end» := i } v x
  let a := self.seeds.own
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let x2 ← mldsa.keccak.Xof.absorb x1 s1
  let v1 := self.seeds.shared
  let i1 := alloc.vec.Vec.len v1
  let x3 ←
    groups.run.KeyGen.waiting_loop1 { start := 0#usize, «end» := i1 } v1 x2
  let i2 := alloc.vec.Vec.len self.share
  let i3 ← 256#usize * i2
  let x4 ←
    groups.run.KeyGen.waiting_loop2 { start := 0#usize, «end» := i3 }
      self.share x3
  let x5 ←
    groups.run.KeyGen.more
      {
        self
          with
          seeds := { own := self.seeds.own, shared := self.seeds.shared },
          share := self.share
      } x4
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.drawn ()
  let x6 ← mldsa.keccak.Xof.with x5 s2
  groups.public.secret 32#usize x6

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::seal]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.seal_loop.body
  (s : groups.copies.Seeds) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sealed : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sealed)
  | some a =>
    let i ← 32#usize * a
    let i1 ← 32#usize * a
    let i2 ← i1 + 32#usize
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sealed { start := i, «end» := i2 }
    let v := s.shared
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i3
    let s2 ← lift (Array.to_slice a1)
    let s3 ← groups.run.cover s1 s2
    let v1 := index_mut_back s3
    ok (cont (iter1, v1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::seal]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.seal_loop
  (iter : core.ops.range.Range Std.Usize) (s : groups.copies.Seeds)
  (places : alloc.vec.Vec Std.Usize)
  (sealed : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, sealed1) => groups.run.KeyGen.seal_loop.body s places iter1
      sealed1)
    (iter, sealed)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::seal]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.seal
  (self : groups.run.KeyGen) (j : Std.Usize) (dealt : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (groups.run.Link × (alloc.vec.Vec Std.U8))
  := do
  let s ← groups.describe.Description.kem self.d j
  let w ← groups.run.KeyGen.draw 32#usize self 2#u8 j
  let (ct1, ss) ← capped.ext.encaps s w
  let s1 := alloc.vec.Vec.deref self.held
  let places ← groups.run.held_by s1 dealt j
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
  let s3 ← lift (Array.to_slice self.own)
  let s4 := alloc.vec.Vec.deref ct1
  let x ← groups.public.keyed s2 self.d.did self.i j s3 s4 ss
  let i := alloc.vec.Vec.len places
  let i1 ← 32#usize * i
  let sealed ← groups.run.stream x i1
  let i2 := alloc.vec.Vec.len places
  let sealed1 ←
    groups.run.KeyGen.seal_loop { start := 0#usize, «end» := i2 } self.seeds
      places sealed
  let s5 ← lift (Array.to_slice (Array.make 3#usize [ 116#u8, 97#u8, 103#u8 ]))
  let s6 ← lift (Array.to_slice self.own)
  let s7 := alloc.vec.Vec.deref ct1
  let x1 ← groups.public.keyed s5 self.d.did self.i j s6 s7 ss
  let s8 := alloc.vec.Vec.deref sealed1
  let x2 ← mldsa.keccak.Xof.with x1 s8
  let tag ← groups.public.secret 32#usize x2
  let s9 := alloc.vec.Vec.deref ct1
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
  let s10 := alloc.vec.Vec.deref sealed1
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s10
  let s11 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) tag ()
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s11
  ok ({ ct := ct1, ss := ss }, out3)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::first]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.first_loop0.body
  (d : groups.describe.Description) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.Usize)
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec groups.run.Link)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w7 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w8 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w9 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w10 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w11 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w11)
  | some a4 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealt a4
    let seed ←
      groups.run.KeyGen.draw 32#usize
        {
          d,
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v,
          dealers := v1,
          seeds := { own := w4, shared := w11 },
          sent := v2,
          roots := w5,
          own := a,
          listed := v3,
          sid := a1,
          salt := a2,
          rho := a3,
          sums := w6,
          share := w7,
          drawn := w8,
          opening := w9,
          guard := w10
        } 1#u8 i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealt a4
    let (a5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) w11 i3
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a5)
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed ()
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a6 := to_slice_mut_back s2
    let v4 := index_mut_back a6
    ok (cont (iter1, v4))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::first]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.first_loop0
  (iter : core.ops.range.Range Std.Usize) (d : groups.describe.Description)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.Usize)
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec groups.run.Link)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize)
  (w7 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w9 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w10 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w11 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, w12) => groups.run.KeyGen.first_loop0.body d i i1 w w1 w2 w3 v
      v1 w4 v2 w6 a v3 a1 a2 a3 w7 w8 w9 w10 w11 dealt iter1 w12)
    (iter, w5)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::first]: loop body 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.first_loop1.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize)
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w7 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w9 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w10 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w11 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec groups.run.Link) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    groups.run.Link) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec groups.run.Link)
    × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v4, out))
  | some a5 =>
    let i2 ←
      groups.run.KeyGen.other
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := { own := w4, shared := w5 },
          sent := v4,
          roots := w6,
          own := a1,
          listed := v3,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w7,
          share := w8,
          drawn := w9,
          opening := w10,
          guard := w11
        } a5
    let s := alloc.vec.Vec.deref dealt
    let (link, out1) ←
      groups.run.KeyGen.seal
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := { own := w4, shared := w5 },
          sent := v4,
          roots := w6,
          own := a1,
          listed := v3,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w7,
          share := w8,
          drawn := w9,
          opening := w10,
          guard := w11
        } i2 s out
    let v5 ← alloc.vec.Vec.push v4 link
    ok (cont (iter1, v5, out1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::first]: loop 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.first_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize)
  (w4 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  (v3 : alloc.vec.Vec groups.run.Link)
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w7 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w9 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w10 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w11 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (dealt : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec groups.run.Link) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v5, out1) => groups.run.KeyGen.first_loop1.body v c a b i i1 w
      w1 w2 w3 v1 v2 w4 w5 w6 a1 v4 a2 a3 a4 w7 w8 w9 w10 w11 dealt iter1 v5
      out1)
    (iter, v3, out)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::first]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.first
  (self : groups.run.KeyGen) :
  Result ((alloc.vec.Vec Std.U8) × groups.run.KeyGen)
  := do
  let n ← groups.run.KeyGen.n self
  let s := alloc.vec.Vec.deref self.dealers
  let dealt ← groups.run.dealt_by s self.i
  let w ← groups.run.KeyGen.draw 32#usize self 4#u8 0#usize
  let w1 ←
    groups.run.KeyGen.draw 32#usize { self with hedge := w } 6#u8 0#usize
  let w2 ←
    groups.run.KeyGen.draw 64#usize
      { self with hedge := w, seeds := { self.seeds with own := w1 } } 0#u8
      0#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w2 ()
  let a ← groups.public.coin self.d self.i s1
  let a1 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
  let i := alloc.vec.Vec.len dealt
  let w3 ←
    groups.run.KeyGen.first_loop0 { start := 0#usize, «end» := i } self.d
      self.i self.round self.kem self.run self.identity w self.held
      self.dealers w1 self.seeds.shared self.sent self.roots a1 self.listed
      self.sid self.salt self.rho self.sums self.share self.drawn self.opening
      self.guard dealt
  let i1 ← n - 1#usize
  let i2 ← capped.ext.KEM + 32#usize
  let i3 ← i1 * i2
  let i4 ← 64#usize + i3
  let i5 ← groups.class.Class.h self.d.class
  let i6 ← 32#usize * i5
  let i7 := alloc.vec.Vec.len dealt
  let i8 ← i6 * i7
  let i9 ← i4 + i8
  let out := alloc.vec.Vec.with_capacity Std.U8 i9
  let s2 ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
  let i10 ← n - 1#usize
  let (v, out2) ←
    groups.run.KeyGen.first_loop1 { start := 0#usize, «end» := i10 }
      self.d.bytes self.d.class self.d.did self.d.dealt self.i self.round
      self.kem self.run self.identity w self.held self.dealers w1 w3 
      self.sent self.roots a1 self.listed self.sid self.salt self.rho 
      self.sums self.share self.drawn self.opening self.guard dealt out1
  let w4 ←
    groups.run.KeyGen.waiting
      {
        self
          with
          hedge := w,
          seeds := { own := w1, shared := w3 },
          sent := v,
          own := a1
      }
  ok (out2,
    {
      self
        with
        hedge := w,
        seeds := { own := w1, shared := w3 },
        sent := v,
        own := a1,
        guard := w4
    })

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::blank]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.blank
  (d : groups.describe.Description) (seed : Array Std.U8 64#usize)
  (i : Std.Usize) (count : Std.U32) (fresh : Array Std.U8 64#usize) :
  Result groups.run.KeyGen
  := do
  let n ← groups.class.Class.n d.class
  let both ← groups.class.Class.polys d.class
  let i1 ← groups.class.Class.h d.class
  let held ← groups.sets.holders n i1 i
  let s ← lift (Array.to_slice (Array.make 3#usize [ 114#u8, 117#u8, 110#u8 ]))
  let x ← groups.draw.hk s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice d.did)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← groups.public.number i
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let a1 ← lift (core.num.U32.to_le_bytes count)
  let s4 ← lift (Array.to_slice a1)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let s5 ← lift (Array.to_slice fresh)
  let run ← mldsa.keccak.Xof.with x4 s5
  let w ← groups.describe.kem_seed seed
  let w1 ← groups.public.secret 64#usize run
  let w2 ← groups.describe.identity_seed seed
  let a2 := Array.repeat 32#usize 0#u8
  let w3 ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
  let s6 := alloc.vec.Vec.deref held
  let v ← groups.run.dealers n s6
  let s7 ← groups.copies.Seeds.blank d.class
  let i2 ← n - 1#usize
  let v1 := alloc.vec.Vec.with_capacity groups.run.Link i2
  let a3 := Array.repeat 64#usize 0#u8
  let i3 ← n - 1#usize
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a3
      i3
  let w4 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v2
  let a4 := Array.repeat 64#usize 0#u8
  let a5 := Array.repeat 64#usize 0#u8
  let a6 := Array.repeat 64#usize 0#u8
  let a7 := Array.repeat 32#usize 0#u8
  let a8 := Array.repeat 256#usize 0#i32
  let i4 ← n - 1#usize
  let i5 ← i4 * both
  let v3 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a8 i5
  let w5 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v3
  let w6 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (Array Std.U32
      256#usize))
  let a9 := Array.repeat 64#usize 0#u8
  let w7 ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a9
  let w8 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U8)
  let a10 := Array.repeat 32#usize 0#u8
  let w9 ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a10
  ok
    {
      d,
      i,
      round := 1#u8,
      kem := w,
      run := w1,
      identity := w2,
      hedge := w3,
      held,
      dealers := v,
      seeds := s7,
      sent := v1,
      roots := w4,
      own := a4,
      listed := (alloc.vec.Vec.new Std.U8),
      sid := a5,
      salt := a6,
      rho := a7,
      sums := w5,
      share := w6,
      drawn := w7,
      opening := w8,
      guard := w9
    }

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::start]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.start
  (seed : Array Std.U8 64#usize) (description : Slice Std.U8) (count : Std.U32)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (groups.run.KeyGen × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← groups.public.for_runs description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← groups.describe.Description.party_of val seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if count = 0#u32
      then ok (core.result.Result.Err Abort.Refused)
      else
        let i ← groups.run.RUNS
        if count > i
        then ok (core.result.Result.Err Abort.Refused)
        else
          let a := Array.repeat 64#usize 0#u8
          let s ← lift (Array.to_slice fresh)
          let s1 ← lift (Array.to_slice a)
          let b ← capped.wipe.same s s1
          if b
          then ok (core.result.Result.Err Abort.Refused)
          else
            let s2 ← lift (Array.to_slice fresh)
            let s3 ← lift (Array.to_slice seed)
            let b1 ← capped.wipe.same s2 s3
            if b1
            then ok (core.result.Result.Err Abort.Refused)
            else
              let k ← groups.run.KeyGen.blank val seed val1 count fresh
              let (message, k1) ← groups.run.KeyGen.first k
              ok (core.result.Result.Ok (k1, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (groups.run.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (groups.run.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::pair_keys]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.pair_keys_loop.body
  (self : groups.run.KeyGen) (kid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 112#u8, 97#u8, 105#u8, 114#u8 ]))
    let x ← groups.draw.hk s
    let s1 ← lift (Array.to_slice kid)
    let x1 ← mldsa.keccak.Xof.with x s1
    let i ← groups.run.KeyGen.pair self a
    let a1 ← groups.public.named i
    let s2 ← lift (Array.to_slice a1)
    let x2 ← mldsa.keccak.Xof.with x1 s2
    let v := self.roots
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v a
    let s3 ← lift (Array.to_slice a2)
    let x3 ← mldsa.keccak.Xof.with x2 s3
    let key ← groups.public.secret 32#usize x3
    let i1 ← groups.run.KeyGen.other self a
    let (a3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) out i1
    let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) key ()
    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
    let a4 := to_slice_mut_back s6
    let v1 := index_mut_back a4
    ok (cont (iter1, v1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::pair_keys]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.pair_keys_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.run.KeyGen)
  (kid : Array Std.U8 64#usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, out1) => groups.run.KeyGen.pair_keys_loop.body self kid iter1
      out1)
    (iter, out)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::pair_keys]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.pair_keys
  (self : groups.run.KeyGen) (kid : Array Std.U8 64#usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let i ← groups.run.KeyGen.n self
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← groups.run.KeyGen.n self
  let i2 ← i1 - 1#usize
  groups.run.KeyGen.pair_keys_loop { start := 0#usize, «end» := i2 } self kid
    out

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::certify]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.certify
  (self : groups.run.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result groups.run.Certified Abort)
  := do
  let s := alloc.vec.Vec.deref self.listed
  let r ← groups.public.record self.d self.sid self.rho self.salt s b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let kid ← groups.public.kid s1
    let s2 := alloc.vec.Vec.deref val
    let r1 ← groups.public.inner self.d s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let pairs ← groups.run.KeyGen.pair_keys self kid
      let s3 := alloc.vec.Vec.deref val
      let w ←
        groups.store.write val1 self.i
          {
            pairs,
            seeds := self.seeds,
            share := self.share,
            drawn := self.drawn
          }
      let s4 := alloc.vec.Vec.deref w
      let string ← groups.public.string kid self.i s3 s4
      let a := self.identity
      let v ← groups.public.certifies kid self.i
      let s5 := alloc.vec.Vec.deref v
      let a1 := self.hedge
      let o ← capped.ext.sign a groups.public.CONTEXT s5 a1
      match o with
      | none => ok (core.result.Result.Err Abort.Nobody)
      | some message =>
        let i ← lift (UScalar.cast .U16 self.i)
        ok (core.result.Result.Ok { kid, i, string, message })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        groups.run.Certified (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.run.Certified (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::guarded]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.guarded (self : groups.run.KeyGen) : Result Bool := do
  let w ← groups.run.KeyGen.waiting self
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a := self.guard
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  capped.wipe.same s s1

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::paired]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.paired
  (self : groups.run.KeyGen) (label : Slice Std.U8) («from» : Std.Usize)
  («to» : Std.Usize) (a : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let x ← groups.draw.hk label
  let s ← lift (Array.to_slice self.salt)
  let x1 ← mldsa.keccak.Xof.with x s
  let a1 ← groups.public.number «from»
  let s1 ← lift (Array.to_slice a1)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let a2 ← groups.public.number «to»
  let s2 ← lift (Array.to_slice a2)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  let v := self.roots
  let a3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v a
  let s3 ← lift (Array.to_slice a3)
  mldsa.keccak.Xof.with x3 s3

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::derived]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.derived
  (self : groups.run.KeyGen) («from» : Std.Usize) («to» : Std.Usize)
  (a : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let b ← groups.public.derives self.d «from» «to»
  let x ←
    if b
    then
      do
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 112#u8, 111#u8, 105#u8, 110#u8, 116#u8 ]))
      groups.run.KeyGen.paired self s «from» «to» a
    else
      do
      let s ←
        lift (Array.to_slice
          (Array.make 5#usize [ 99#u8, 111#u8, 118#u8, 101#u8, 114#u8 ]))
      groups.run.KeyGen.paired self s «from» «to» a
  let i ← 1#u32 <<< 20#i32
  let i1 ← i - 1#u32
  let i2 ← groups.class.Class.l self.d.class
  let i3 ← prime.PRIME
  groups.points.below x i1 i3 i2

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::agree]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.agree
  (self : groups.run.KeyGen) («from» : Std.Usize) («to» : Std.Usize)
  (a : Std.Usize) (sent : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 97#u8, 103#u8, 114#u8, 101#u8, 101#u8 ]))
  let x ← groups.run.KeyGen.paired self s «from» «to» a
  let both ← groups.class.Class.polys self.d.class
  let v := self.sums
  let i ← a * both
  let i1 ← a + 1#usize
  let i2 ← i1 * both
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.I32 256#usize)) v { start := i, «end» := i2 }
  let x1 ← groups.run.absorb_sums x s1
  let w ← groups.run.KeyGen.derived self «from» «to» a
  let s2 := alloc.vec.Vec.deref w
  let w1 ← groups.points.packed s2
  let s3 := alloc.vec.Vec.deref w1
  let x2 ← mldsa.keccak.Xof.with x1 s3
  let x3 ← mldsa.keccak.Xof.with x2 sent
  groups.public.secret 32#usize x3

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::take_point]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.take_point
  (self : groups.run.KeyGen) (r : groups.public.Reader) (b : Slice Std.U8)
  (a : Std.Usize) :
  Result (Bool × groups.run.KeyGen × groups.public.Reader)
  := do
  let j ← groups.run.KeyGen.other self a
  let i ← groups.public.sent_len self.d j self.i
  let (sent, r1) ← groups.public.Reader.take r b i
  let (tag, r2) ← groups.public.Reader.take r1 b 32#usize
  let (values, below) ← groups.points.unpacked sent
  let w ← groups.run.KeyGen.agree self j self.i a sent
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let b1 ← capped.wipe.same s tag
  let fine ← if b1
             then ok below
             else ok false
  if fine
  then
    let b2 ← core.slice.Slice.is_empty sent
    if b2
    then ok (true, self, r2)
    else
      let covered ← groups.run.KeyGen.derived self j self.i a
      let v := self.share
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
      let s2 := alloc.vec.Vec.deref values
      let s3 ← groups.points.add_times s1 1#u32 s2
      let v1 := deref_mut_back s3
      let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let i1 ← prime.PRIME
      let i2 ← i1 - 1#u32
      let s5 := alloc.vec.Vec.deref covered
      let s6 ← groups.points.add_times s4 i2 s5
      let v2 := deref_mut_back1 s6
      ok (true, { self with share := v2 }, r2)
  else ok (false, self, r2)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::list]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.list
  (self : groups.run.KeyGen) (b : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × groups.run.KeyGen)
  := do
  let i ← groups.run.KeyGen.n self
  let i1 ← 64#usize * i
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := i1 }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i2 ← 64#usize * self.i
  let i3 ← 64#usize * self.i
  let i4 ← i3 + 64#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := i2, «end» := i4 }
  let b1 ←
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s1 self.own
  if b1
  then ok (core.result.Result.Ok (), { self with listed := v })
  else ok (core.result.Result.Err Abort.Nobody, { self with listed := v })

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::open]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.open_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : groups.run.KeyGen) (r : groups.public.Reader) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × groups.run.KeyGen ×
    groups.public.Reader × Bool) (groups.run.KeyGen × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, fine))
  | some a =>
    let (b1, self1, r1) ← groups.run.KeyGen.take_point self r b a
    ok (cont (iter1, self1, r1, fine && b1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::open]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.run.KeyGen)
  (b : Slice Std.U8) (r : groups.public.Reader) (fine : Bool) :
  Result (groups.run.KeyGen × Bool)
  := do
  loop
    (fun (iter1, self1, r1, fine1) => groups.run.KeyGen.open_loop.body b iter1
      self1 r1 fine1)
    (iter, self, r, fine)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::open]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.open
  (self : groups.run.KeyGen) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    groups.run.KeyGen)
  := do
  let n ← groups.run.KeyGen.n self
  let l ← groups.class.Class.l self.d.class
  let i := Slice.len b
  let i1 ← 64#usize * n
  let i2 ← n - 1#usize
  let i3 ← 32#usize * i2
  let i4 ← i1 + i3
  let i5 ← groups.points.SHORT * l
  let i6 ← groups.class.Class.t self.d.class
  let i7 ← n - i6
  let i8 ← i5 * i7
  let i9 ← i4 + i8
  if i != i9
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let (r, self1) ← groups.run.KeyGen.list self b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i10 ← 64#usize * n
      let i11 ← n - 1#usize
      let (self2, fine) ←
        groups.run.KeyGen.open_loop { start := 0#usize, «end» := i11 } self1 b
          { «at» := i10 } true
      if fine
      then
        let w ←
          capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
            I32.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (Array
            Std.I32 256#usize))
        let w1 ← groups.run.KeyGen.waiting { self2 with sums := w }
        let v := self2.opening
        let s := alloc.vec.Vec.deref v
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        ok (core.result.Result.Ok v1, { self2 with sums := w, guard := w1 })
      else ok (core.result.Result.Err Abort.Nobody, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self1)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::contribution]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.contribution_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link) (a1 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w6 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w7 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w8 : capped.wipe.Wiped (Array Std.U8 32#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w9 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v5 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 64#usize))) × (alloc.vec.Vec (Array Std.U32
    256#usize))) ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w9, v5))
  | some a5 =>
    let s1 ←
      lift (Array.to_slice
        (Array.make 4#usize [ 109#u8, 97#u8, 115#u8, 107#u8 ]))
    let x ← groups.draw.hk s1
    let s2 ← lift (Array.to_slice a3)
    let x1 ← mldsa.keccak.Xof.with x s2
    let i2 ←
      groups.run.KeyGen.pair
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := s,
          sent := v3,
          roots := w9,
          own := a1,
          listed := v4,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w4,
          share := w5,
          drawn := w6,
          opening := w7,
          guard := w8
        } a5
    let a6 ← groups.public.named i2
    let s3 ← lift (Array.to_slice a6)
    let x2 ← mldsa.keccak.Xof.with x1 s3
    let a7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) w9 a5
    let s4 ← lift (Array.to_slice a7)
    let mask ← mldsa.keccak.Xof.with x2 s4
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v5)
    let i3 ← 1#u32 <<< 23#i32
    let i4 ← i3 - 1#u32
    let w10 ← groups.points.below mask i4 mldsa.ring.Q k
    let s6 := alloc.vec.Vec.deref w10
    let s7 ← groups.run.add_all s5 s6 (a5 >= i)
    let v6 := deref_mut_back s7
    ok (cont (iter1, w9, v6))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::contribution]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.contribution_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w9 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (v5 : alloc.vec.Vec (Array Std.U32 256#usize)) (k : Std.Usize) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, w10, v6) => groups.run.KeyGen.contribution_loop.body v c a b i
      i1 w w1 w2 w3 v1 v2 s v3 a1 v4 a2 a3 a4 w5 w6 w7 w8 w9 k iter1 w10 v6)
    (iter, w4, v5)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::contribution]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.contribution
  (self : groups.run.KeyGen) (part : Slice (Array Std.I32 256#usize)) :
  Result (core.result.Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← groups.deal.image self.d.class self.rho part
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k := alloc.vec.Vec.len val
    let i ← groups.run.KeyGen.n self
    let i1 ← i - 1#usize
    let (w, v) ←
      groups.run.KeyGen.contribution_loop { start := 0#usize, «end» := i1 }
        self.d.bytes self.d.class self.d.did self.d.dealt self.i self.round
        self.kem self.run self.identity self.hedge self.held self.dealers
        self.seeds self.sent self.roots self.own self.listed self.sid 
        self.salt self.rho self.sums self.share self.drawn self.opening
        self.guard val k
    let i2 ← groups.public.opening_len self.d
    let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
    let out ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ← groups.public.pack s s1 0#usize
    let v2 := deref_mut_back s2
    let i3 := alloc.vec.Vec.len v2
    let «at» ← i3 - 32#usize
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := «at» }
    let w1 ←
      groups.run.KeyGen.draw 32#usize { self with roots := w } 3#u8 0#usize
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let v3 := index_mut_back s5
    ok (core.result.Result.Ok v3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::covered]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.covered
  (self : groups.run.KeyGen) (places : Slice Std.U32)
  (values : Slice (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (a : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let j ← groups.run.KeyGen.other self a
  let b ← groups.public.derives self.d self.i j
  if b
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    let point ← groups.points.through places values i1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut point)
    let w ← groups.run.KeyGen.derived self self.i j a
    let s1 := alloc.vec.Vec.deref w
    let s2 ← groups.points.add_times s 1#u32 s1
    let v := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref v
    let w1 ← groups.points.packed s3
    let s4 := alloc.vec.Vec.deref w1
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    let s5 := alloc.vec.Vec.deref out
    ct.open_slice core.marker.CopyU8 s5
    ok out

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::fixed_points]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.fixed_points_loop0.body
  (part : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (first : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some c =>
    let i ← c / 256#usize
    let i1 ← c % 256#usize
    let a ← Slice.index_usize part i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let i4 ← prime.reduce_signed i3
    let i5 ← c / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) first i5
    let i6 ← c % 256#usize
    let a2 ← Array.update a1 i6 i4
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::fixed_points]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.fixed_points_loop0
  (iter : core.ops.range.Range Std.Usize)
  (part : Slice (Array Std.I32 256#usize))
  (first : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, first1) => groups.run.KeyGen.fixed_points_loop0.body part
      iter1 first1)
    (iter, first)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::fixed_points]: loop body 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.fixed_points_loop1.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w9 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))))) ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, values))
  | some a5 =>
    let i2 ←
      groups.run.KeyGen.other
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := s,
          sent := v3,
          roots := w4,
          own := a1,
          listed := v4,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w5,
          share := w6,
          drawn := w7,
          opening := w8,
          guard := w9
        } a5
    let b1 ←
      groups.public.derives { bytes := v, «class» := c, did := a, dealt := b }
        i i2
    if b1
    then
      let i3 ←
        groups.run.KeyGen.other
          {
            d := { bytes := v, «class» := c, did := a, dealt := b },
            i,
            round := i1,
            kem := w,
            run := w1,
            identity := w2,
            hedge := w3,
            held := v1,
            dealers := v2,
            seeds := s,
            sent := v3,
            roots := w4,
            own := a1,
            listed := v4,
            sid := a2,
            salt := a3,
            rho := a4,
            sums := w5,
            share := w6,
            drawn := w7,
            opening := w8,
            guard := w9
          } a5
      let i4 ← lift (UScalar.cast .U32 i3)
      let i5 ← i4 + 1#u32
      let places1 ← alloc.vec.Vec.push places i5
      let i6 ←
        groups.run.KeyGen.other
          {
            d := { bytes := v, «class» := c, did := a, dealt := b },
            i,
            round := i1,
            kem := w,
            run := w1,
            identity := w2,
            hedge := w3,
            held := v1,
            dealers := v2,
            seeds := s,
            sent := v3,
            roots := w4,
            own := a1,
            listed := v4,
            sid := a2,
            salt := a3,
            rho := a4,
            sums := w5,
            share := w6,
            drawn := w7,
            opening := w8,
            guard := w9
          } a5
      let w10 ←
        groups.run.KeyGen.derived
          {
            d := { bytes := v, «class» := c, did := a, dealt := b },
            i,
            round := i1,
            kem := w,
            run := w1,
            identity := w2,
            hedge := w3,
            held := v1,
            dealers := v2,
            seeds := s,
            sent := v3,
            roots := w4,
            own := a1,
            listed := v4,
            sid := a2,
            salt := a3,
            rho := a4,
            sums := w5,
            share := w6,
            drawn := w7,
            opening := w8,
            guard := w9
          } i i6 a5
      let values1 ← alloc.vec.Vec.push values w10
      ok (cont (iter1, places1, values1))
    else ok (cont (iter1, places, values))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::fixed_points]: loop 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.fixed_points_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w9 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  loop
    (fun (iter1, places1, values1) => groups.run.KeyGen.fixed_points_loop1.body
      v c a b i i1 w w1 w2 w3 v1 v2 s v3 w4 a1 v4 a2 a3 a4 w5 w6 w7 w8 w9 iter1
      places1 values1)
    (iter, places, values)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::fixed_points]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.fixed_points
  (self : groups.run.KeyGen) (part : Slice (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let l ← groups.class.Class.l self.d.class
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      l
  let first ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i ← 256#usize * l
  let first1 ←
    groups.run.KeyGen.fixed_points_loop0 { start := 0#usize, «end» := i } part
      first
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#u32 ] : Array Std.U32
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i1 ← groups.class.Class.t self.d.class
  let values :=
    alloc.vec.Vec.with_capacity (capped.wipe.Wiped (alloc.vec.Vec (Array
      Std.U32 256#usize))) i1
  let values1 ← alloc.vec.Vec.push values first1
  let i2 ← groups.run.KeyGen.n self
  let i3 ← i2 - 1#usize
  groups.run.KeyGen.fixed_points_loop1 { start := 0#usize, «end» := i3 }
    self.d.bytes self.d.class self.d.did self.d.dealt self.i self.round
    self.kem self.run self.identity self.hedge self.held self.dealers
    self.seeds self.sent self.roots self.own self.listed self.sid self.salt
    self.rho self.sums self.share self.drawn self.opening self.guard ret
    values1

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::points]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.points_loop.body
  (d : groups.describe.Description) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v2 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w9 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize)))) (iter : core.ops.range.Range Std.Usize)
  (share : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, out))
  | some a4 =>
    let s1 := alloc.vec.Vec.deref places
    let s2 := alloc.vec.Vec.deref values
    let v4 ←
      groups.run.KeyGen.covered
        {
          d,
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v,
          dealers := v1,
          seeds := s,
          sent := v2,
          roots := w4,
          own := a,
          listed := v3,
          sid := a1,
          salt := a2,
          rho := a3,
          sums := w5,
          share := w6,
          drawn := w7,
          opening := w8,
          guard := w9
        } s1 s2 a4
    let out1 ← alloc.vec.Vec.push out v4
    let i2 ←
      groups.run.KeyGen.other
        {
          d,
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v,
          dealers := v1,
          seeds := s,
          sent := v2,
          roots := w4,
          own := a,
          listed := v3,
          sid := a1,
          salt := a2,
          rho := a3,
          sums := w5,
          share := w6,
          drawn := w7,
          opening := w8,
          guard := w9
        } a4
    let b ← groups.public.derives d i2 i
    if b
    then
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut share)
      let i3 ←
        groups.run.KeyGen.other
          {
            d,
            i,
            round := i1,
            kem := w,
            run := w1,
            identity := w2,
            hedge := w3,
            held := v,
            dealers := v1,
            seeds := s,
            sent := v2,
            roots := w4,
            own := a,
            listed := v3,
            sid := a1,
            salt := a2,
            rho := a3,
            sums := w5,
            share := w6,
            drawn := w7,
            opening := w8,
            guard := w9
          } a4
      let w10 ←
        groups.run.KeyGen.derived
          {
            d,
            i,
            round := i1,
            kem := w,
            run := w1,
            identity := w2,
            hedge := w3,
            held := v,
            dealers := v1,
            seeds := s,
            sent := v2,
            roots := w4,
            own := a,
            listed := v3,
            sid := a1,
            salt := a2,
            rho := a3,
            sums := w5,
            share := w6,
            drawn := w7,
            opening := w8,
            guard := w9
          } i3 i a4
      let s4 := alloc.vec.Vec.deref w10
      let s5 ← groups.points.add_times s3 1#u32 s4
      let v5 := deref_mut_back s5
      ok (cont (iter1, v5, out1))
    else ok (cont (iter1, share, out1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::points]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.points_loop
  (iter : core.ops.range.Range Std.Usize) (d : groups.describe.Description)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v2 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w9 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (places : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
  256#usize))))
  (share : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, share1, out1) => groups.run.KeyGen.points_loop.body d i i1 w
      w1 w2 w3 v v1 s v2 w4 a v3 a1 a2 a3 w5 w6 w7 w8 w9 places values iter1
      share1 out1)
    (iter, share, out)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::points]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.points
  (self : groups.run.KeyGen) (part : Slice (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × groups.run.KeyGen)
  := do
  let (places, values) ← groups.run.KeyGen.fixed_points self part
  let s := alloc.vec.Vec.deref places
  let s1 := alloc.vec.Vec.deref values
  let i ← lift (UScalar.cast .U32 self.i)
  let i1 ← i + 1#u32
  let share ← groups.points.through s s1 i1
  let i2 ← groups.run.KeyGen.n self
  let i3 ← i2 - 1#usize
  let (share1, out) ←
    groups.run.KeyGen.points_loop { start := 0#usize, «end» := i3 } self.d
      self.i self.round self.kem self.run self.identity self.hedge self.held
      self.dealers self.seeds self.sent self.roots self.own self.listed
      self.sid self.salt self.rho self.sums self.share self.drawn self.opening
      self.guard places values share (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  ok (out, { self with share := share1 })

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::draw_own]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.draw_own
  (self : groups.run.KeyGen) (source : groups.copies.Source) :
  Result (core.result.Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))) × (capped.wipe.Wiped (Array Std.U8 64#usize))) Abort)
  := do
  let w ← groups.run.KeyGen.draw 64#usize self 5#u8 0#usize
  let part ← groups.copies.Source.part source self.i self.seeds w
  let o ← groups.rests.Source.drawn source self.i self.seeds
  match part with
  | none => ok (core.result.Result.Err Abort.Fault)
  | some part1 =>
    match o with
    | none => ok (core.result.Result.Err Abort.Fault)
    | some drawn => ok (core.result.Result.Ok (part1, drawn))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::draw_sums]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.draw_sums_loop.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w6 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w7 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w8 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (source : groups.copies.Source) (both : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w9 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool) ((capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w9, good))
  | some a5 =>
    let i2 ←
      groups.run.KeyGen.other
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := s,
          sent := v3,
          roots := w4,
          own := a1,
          listed := v4,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w9,
          share := w5,
          drawn := w6,
          opening := w7,
          guard := w8
        } a5
    let o1 ← groups.copies.Source.sum source i s i2
    match o1 with
    | none => ok (cont (iter1, w9, false))
    | some x =>
      let i3 ← a5 * both
      let i4 ← a5 + 1#usize
      let i5 ← i4 * both
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          (Array Std.I32 256#usize)) w9 { start := i3, «end» := i5 }
      let s2 := alloc.vec.Vec.deref x
      let s3 ←
        core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
          core.marker.CopyI32) s1 s2
      let v5 := index_mut_back s3
      ok (cont (iter1, v5, good))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::draw_sums]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.draw_sums_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w9 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (source : groups.copies.Source) (both : Std.Usize) (good : Bool) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, w10, good1) => groups.run.KeyGen.draw_sums_loop.body v c a b i
      i1 w w1 w2 w3 v1 v2 s v3 w4 a1 v4 a2 a3 a4 w6 w7 w8 w9 source both iter1
      w10 good1)
    (iter, w5, good)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::draw_sums]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.draw_sums
  (self : groups.run.KeyGen) (source : groups.copies.Source) :
  Result (Bool × groups.run.KeyGen)
  := do
  let both ← groups.class.Class.polys self.d.class
  let i ← groups.run.KeyGen.n self
  let i1 ← i - 1#usize
  let (w, good) ←
    groups.run.KeyGen.draw_sums_loop { start := 0#usize, «end» := i1 }
      self.d.bytes self.d.class self.d.did self.d.dealt self.i self.round
      self.kem self.run self.identity self.hedge self.held self.dealers
      self.seeds self.sent self.roots self.own self.listed self.sid self.salt
      self.rho self.sums self.share self.drawn self.opening self.guard source
      both true
  ok (good, { self with sums := w })

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::draws]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.draws
  (self : groups.run.KeyGen) :
  Result ((core.result.Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))) Abort) × groups.run.KeyGen)
  := do
  let source ← groups.copies.Source.new self.d.class self.sid self.salt
  let r ← groups.run.KeyGen.draw_own self source
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (part, drawn) := val
    let (b, self1) ← groups.run.KeyGen.draw_sums self source
    if b
    then
      let r1 ← groups.run.KeyGen.draw_own self1 source
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref part
        let (w, w1) := val1
        let s1 := alloc.vec.Vec.deref w
        let i ← groups.run.differ s s1
        let b1 ← ct.open core.core.marker.CopyBool (i = 0#i32)
        if b1
        then
          let s2 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) drawn ()
          let s3 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
          let b2 ← capped.wipe.same s2 s3
          if b2
          then ok (core.result.Result.Ok part, { self1 with drawn := drawn })
          else ok (core.result.Result.Err Abort.Fault, self1)
        else ok (core.result.Result.Err Abort.Fault, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
            (core.convert.FromSame Abort) residual
        ok (r2, self1)
    else ok (core.result.Result.Err Abort.Fault, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
        (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::same_of]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.same_of
  (self : groups.run.KeyGen) («from» : Std.Usize) («to» : Std.Usize)
  (a : Std.Usize) (link : groups.run.Link) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 97#u8, 109#u8, 101#u8 ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 := alloc.vec.Vec.deref link.ct
  let a1 := link.ss
  let x ← groups.public.keyed s self.sid «from» «to» s1 s2 a1
  let v := self.roots
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v a
  let s3 ← lift (Array.to_slice a2)
  let x1 ← mldsa.keccak.Xof.with x s3
  groups.public.secret 32#usize x1

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::all_same]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.all_same_loop.body
  (self : groups.run.KeyGen) (sames : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    let i ← groups.run.KeyGen.other self a
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        groups.run.Link) self.sent a
    let due ← groups.run.KeyGen.same_of self i self.i a l
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) due ()
    let i1 ← 32#usize * a
    let i2 ← 32#usize * a
    let i3 ← i2 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sames { start := i1, «end» := i3 }
    let b ← capped.wipe.same s s1
    ok (cont (iter1, fine && b))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::all_same]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.all_same_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.run.KeyGen)
  (sames : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => groups.run.KeyGen.all_same_loop.body self sames
      iter1 fine1)
    (iter, fine)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::all_same]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.all_same
  (self : groups.run.KeyGen) (sames : Slice Std.U8) : Result Bool := do
  let i ← groups.run.KeyGen.n self
  let i1 ← i - 1#usize
  groups.run.KeyGen.all_same_loop { start := 0#usize, «end» := i1 } self sames
    true

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::commit]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.commit_loop.body
  (d : groups.describe.Description) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v2 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize)) (v4 : alloc.vec.Vec Std.U8)
  (w8 : capped.wipe.Wiped (Array Std.U8 32#usize)) (i2 : Std.Usize)
  (sent : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a4 =>
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) sent a4
    let s1 := alloc.vec.Vec.deref v5
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    let i3 ←
      groups.run.KeyGen.other
        {
          d,
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v,
          dealers := v1,
          seeds := s,
          sent := v2,
          roots := w4,
          own := a,
          listed := v3,
          sid := a1,
          salt := a2,
          rho := a3,
          sums := w5,
          share := w6,
          drawn := w7,
          opening := v4,
          guard := w8
        } a4
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) sent a4
    let s2 := alloc.vec.Vec.deref v6
    let w9 ←
      groups.run.KeyGen.agree
        {
          d,
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v,
          dealers := v1,
          seeds := s,
          sent := v2,
          roots := w4,
          own := a,
          listed := v3,
          sid := a1,
          salt := a2,
          rho := a3,
          sums := w5,
          share := w6,
          drawn := w7,
          opening := v4,
          guard := w8
        } i2 i3 a4 s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w9 ()
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
    ok (cont (iter1, out2))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::commit]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.commit_loop
  (iter : core.ops.range.Range Std.Usize) (d : groups.describe.Description)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v2 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize)) (v4 : alloc.vec.Vec Std.U8)
  (w8 : capped.wipe.Wiped (Array Std.U8 32#usize)) (i2 : Std.Usize)
  (sent : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => groups.run.KeyGen.commit_loop.body d i i1 w w1 w2 w3
      v v1 s v2 w4 a v3 a1 a2 a3 w5 w6 w7 v4 w8 i2 sent iter1 out1)
    (iter, out)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::commit]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.commit
  (self : groups.run.KeyGen) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    groups.run.KeyGen)
  := do
  let n ← groups.run.KeyGen.n self
  let i := Slice.len b
  let i1 ← 64#usize * n
  let i2 ← n - 1#usize
  let i3 ← 32#usize * i2
  let i4 ← i1 + i3
  if i != i4
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let i5 ← 64#usize * n
    let coins ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b { «end» := i5 }
    let s := alloc.vec.Vec.deref self.listed
    let b1 ← groups.public.coins_open self.d s coins
    if b1
    then
      let i6 ← 64#usize * n
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := i6 }
      let b2 ← groups.run.KeyGen.all_same self s1
      if b2
      then
        let (a, a1) ← groups.public.toss self.d self.sid coins
        let (r, self1) ←
          groups.run.KeyGen.draws
            {
              self
                with
                sent := (alloc.vec.Vec.new groups.run.Link),
                salt := a1,
                rho := a
            }
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s2 := alloc.vec.Vec.deref val
          let (sent, self2) ← groups.run.KeyGen.points self1 s2
          let s3 := alloc.vec.Vec.deref val
          let r1 ← groups.run.KeyGen.contribution self2 s3
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let a2 := Array.repeat 64#usize 0#u8
            let w ←
              capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
            let s4 := alloc.vec.Vec.deref val1
            let a3 ← groups.public.commitment self2.sid self.i s4
            let a4 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                a3
            let w1 ←
              groups.run.KeyGen.waiting
                { self2 with run := w, own := a4, opening := val1 }
            let i7 ← n - 1#usize
            let i8 ← 32#usize * i7
            let i9 ← 64#usize + i8
            let s5 := alloc.vec.Vec.deref sent
            let i10 ← groups.run.total s5
            let i11 ← i9 + i10
            let out := alloc.vec.Vec.with_capacity Std.U8 i11
            let s6 ← lift (Array.to_slice a4)
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
            let i12 ← n - 1#usize
            let out2 ←
              groups.run.KeyGen.commit_loop { start := 0#usize, «end» := i12 }
                self2.d self2.i self2.round self2.kem w self2.identity
                self2.hedge self2.held self2.dealers self2.seeds self2.sent
                self2.roots a4 self2.listed self2.sid self2.salt self2.rho
                self2.sums self2.share self2.drawn val1 w1 self.i sent out1
            ok (core.result.Result.Ok out2,
              { self2 with run := w, own := a4, opening := val1, guard := w1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r2, self2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r1, self1)
      else ok (core.result.Result.Err Abort.Nobody, self)
    else ok (core.result.Result.Err Abort.Nobody, self)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::unseal]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.unseal_loop.body
  («from» : alloc.vec.Vec Std.Usize) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (s : groups.copies.Seeds) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × groups.copies.Seeds)
    groups.copies.Seeds)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some a =>
    let v1 := s.shared
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «from» a
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v1 i
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let i1 ← 32#usize * a
    let i2 ← 32#usize * a
    let i3 ← i2 + 32#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i3 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let a2 := to_slice_mut_back s3
    let v2 := index_mut_back a2
    ok (cont (iter1, { s with shared := v2 }))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::unseal]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.unseal_loop
  (iter : core.ops.range.Range Std.Usize) (s : groups.copies.Seeds)
  («from» : alloc.vec.Vec Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result groups.copies.Seeds
  := do
  loop
    (fun (iter1, s1) => groups.run.KeyGen.unseal_loop.body «from» v iter1 s1)
    (iter, s)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::unseal]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.unseal
  (self : groups.run.KeyGen) (r : groups.public.Reader) (b : Slice Std.U8)
  (j : Std.Usize) (got : alloc.vec.Vec groups.run.Link) :
  Result (Bool × groups.run.KeyGen × groups.public.Reader × (alloc.vec.Vec
    groups.run.Link))
  := do
  let s := alloc.vec.Vec.deref self.dealers
  let «from» ← groups.run.dealt_by s j
  let (s1, r1) ← groups.public.Reader.take r b capped.ext.KEM
  let ct1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let i := alloc.vec.Vec.len «from»
  let i1 ← 32#usize * i
  let (sealed, r2) ← groups.public.Reader.take r1 b i1
  let (sent, r3) ← groups.public.Reader.take r2 b 32#usize
  let a := self.kem
  let s2 := alloc.vec.Vec.deref ct1
  let ss ← capped.ext.decaps a s2
  let i2 ← 64#usize * j
  let i3 ← 64#usize * j
  let i4 ← i3 + 64#usize
  let cm ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.listed { start := i2, «end» := i4 }
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ 116#u8, 97#u8, 103#u8 ]))
  let s4 := alloc.vec.Vec.deref ct1
  let x ← groups.public.keyed s3 self.d.did j self.i cm s4 ss
  let x1 ← mldsa.keccak.Xof.with x sealed
  let tag ← groups.public.secret 32#usize x1
  let s5 ← lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
  let s6 := alloc.vec.Vec.deref ct1
  let x2 ← groups.public.keyed s5 self.d.did j self.i cm s6 ss
  let i5 := Slice.len sealed
  let seeds ← groups.run.stream x2 i5
  let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seeds)
  let s8 ← groups.run.cover s7 sealed
  let i6 := alloc.vec.Vec.len «from»
  let v := deref_mut_back s8
  let s9 ←
    groups.run.KeyGen.unseal_loop { start := 0#usize, «end» := i6 } self.seeds
      «from» v
  let got1 ← alloc.vec.Vec.push got ({ ct := ct1, ss := ss } : groups.run.Link)
  let s10 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) tag ()
  let b1 ← capped.wipe.same s10 sent
  ok (b1, { self with seeds := s9 }, r3, got1)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::compare]: loop body 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.compare_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : groups.run.KeyGen) (r : groups.public.Reader)
  (got : alloc.vec.Vec groups.run.Link) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × groups.run.KeyGen ×
    groups.public.Reader × (alloc.vec.Vec groups.run.Link) × Bool)
    (groups.run.KeyGen × (alloc.vec.Vec groups.run.Link) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, got, fine))
  | some a =>
    let i ← groups.run.KeyGen.other self a
    let (b1, self1, r1, got1) ← groups.run.KeyGen.unseal self r b i got
    ok (cont (iter1, self1, r1, got1, fine && b1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::compare]: loop 0:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.compare_loop0
  (iter : core.ops.range.Range Std.Usize) (self : groups.run.KeyGen)
  (b : Slice Std.U8) (r : groups.public.Reader)
  (got : alloc.vec.Vec groups.run.Link) (fine : Bool) :
  Result (groups.run.KeyGen × (alloc.vec.Vec groups.run.Link) × Bool)
  := do
  loop
    (fun (iter1, self1, r1, got1, fine1) =>
      groups.run.KeyGen.compare_loop0.body b iter1 self1 r1 got1 fine1)
    (iter, self, r, got, fine)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::compare]: loop body 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.run.KeyGen.compare_loop1.body
  (v : alloc.vec.Vec Std.U8) (c : groups.class.Class)
  (a : Array Std.U8 64#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U8)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link) (a1 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w6 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w7 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w8 : capped.wipe.Wiped (Array Std.U8 32#usize)) (i2 : Std.Usize)
  (got : alloc.vec.Vec groups.run.Link) (source : groups.copies.Source)
  (iter : core.ops.range.Range Std.Usize)
  (w9 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 64#usize))) × (alloc.vec.Vec Std.U8))
    ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w9, out))
  | some a5 =>
    let i3 ←
      groups.run.KeyGen.pair
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := s,
          sent := v3,
          roots := w9,
          own := a1,
          listed := v4,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w4,
          share := w5,
          drawn := w6,
          opening := w7,
          guard := w8
        } a5
    let root ← groups.copies.Source.root source i2 s i3
    let (a6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) w9 a5
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a6)
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) root ()
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let a7 := to_slice_mut_back s3
    let v5 := index_mut_back a7
    let i4 ←
      groups.run.KeyGen.other
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := s,
          sent := v3,
          roots := v5,
          own := a1,
          listed := v4,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w4,
          share := w5,
          drawn := w6,
          opening := w7,
          guard := w8
        } a5
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        groups.run.Link) got a5
    let w10 ←
      groups.run.KeyGen.same_of
        {
          d := { bytes := v, «class» := c, did := a, dealt := b },
          i,
          round := i1,
          kem := w,
          run := w1,
          identity := w2,
          hedge := w3,
          held := v1,
          dealers := v2,
          seeds := s,
          sent := v3,
          roots := v5,
          own := a1,
          listed := v4,
          sid := a2,
          salt := a3,
          rho := a4,
          sums := w4,
          share := w5,
          drawn := w6,
          opening := w7,
          guard := w8
        } i2 i4 a5 l
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w10 ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
    ok (cont (iter1, v5, out1))

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::compare]: loop 1:
    Source: 'rime-earned/src/groups/run.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.run.KeyGen.compare_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (c : groups.class.Class) (a : Array Std.U8 64#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U8) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w3 : capped.wipe.Wiped (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.Usize) (s : groups.copies.Seeds)
  (v3 : alloc.vec.Vec groups.run.Link)
  (w4 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize)))
  (a1 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize)
  (w5 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (w6 : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (w7 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w8 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w9 : capped.wipe.Wiped (Array Std.U8 32#usize)) (i2 : Std.Usize)
  (got : alloc.vec.Vec groups.run.Link) (source : groups.copies.Source)
  (out : alloc.vec.Vec Std.U8) :
  Result ((capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, w10, out1) => groups.run.KeyGen.compare_loop1.body v c a b i
      i1 w w1 w2 w3 v1 v2 s v3 a1 v4 a2 a3 a4 w5 w6 w7 w8 w9 i2 got source
      iter1 w10 out1)
    (iter, w4, out)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::compare]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.compare
  (self : groups.run.KeyGen) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    groups.run.KeyGen)
  := do
  let n ← groups.run.KeyGen.n self
  let i := alloc.vec.Vec.len self.held
  let s := alloc.vec.Vec.deref self.dealers
  let v ← groups.run.dealt_by s self.i
  let i1 := alloc.vec.Vec.len v
  let others ← i - i1
  let i2 := Slice.len b
  let i3 ← 64#usize * n
  let i4 ← capped.ext.KEM + 32#usize
  let i5 ← n - 1#usize
  let i6 ← i4 * i5
  let i7 ← i3 + i6
  let i8 ← 32#usize * others
  let i9 ← i7 + i8
  if i2 != i9
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let (r, self1) ← groups.run.KeyGen.list self b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i10 ← 64#usize * n
      let i11 ← n - 1#usize
      let got := alloc.vec.Vec.with_capacity groups.run.Link i11
      let i12 ← n - 1#usize
      let (self2, got1, fine) ←
        groups.run.KeyGen.compare_loop0 { start := 0#usize, «end» := i12 }
          self1 b { «at» := i10 } got true
      if fine
      then
        let a := Array.repeat 64#usize 0#u8
        let w ←
          capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
        let s1 := alloc.vec.Vec.deref self2.listed
        let a1 ← groups.public.view self2.d s1
        let a2 := Array.repeat 64#usize 0#u8
        let source ← groups.copies.Source.new self2.d.class a1 a2
        let i13 ← n - 1#usize
        let i14 ← 32#usize * i13
        let i15 ← 64#usize + i14
        let out := alloc.vec.Vec.with_capacity Std.U8 i15
        let w1 ←
          groups.run.KeyGen.draw 64#usize { self2 with kem := w, sid := a1 }
            0#u8 0#usize
        let s2 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
        let i16 ← n - 1#usize
        let (w2, out2) ←
          groups.run.KeyGen.compare_loop1 { start := 0#usize, «end» := i16 }
            self2.d.bytes self2.d.class self2.d.did self2.d.dealt self2.i
            self2.round w self2.run self2.identity self2.hedge self2.held
            self2.dealers self2.seeds self2.sent self2.roots self2.own
            self2.listed a1 self2.salt self2.rho self2.sums self2.share
            self2.drawn self2.opening self2.guard self.i got1 source out1
        let w3 ←
          groups.run.KeyGen.waiting
            { self2 with kem := w, roots := w2, sid := a1 }
        ok (core.result.Result.Ok out2,
          { self2 with kem := w, roots := w2, sid := a1, guard := w3 })
      else ok (core.result.Result.Err Abort.Nobody, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self1)

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::step]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.step
  (self : groups.run.KeyGen) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    groups.run.KeyGen)
  := do
  match self.round with
  | 1#uscalar => groups.run.KeyGen.compare self b
  | 2#uscalar => groups.run.KeyGen.commit self b
  | _ => groups.run.KeyGen.open self b

/-- [rime_earned::groups::run::{rime_earned::groups::run::KeyGen}::reply]:
    Source: 'rime-earned/src/groups/run.rs' -/
def _root_.rime_earned.groups.run.KeyGen.reply
  (self : groups.run.KeyGen) (b : Slice Std.U8) :
  Result (core.result.Result groups.run.Next Abort)
  := do
  let b1 ← groups.run.KeyGen.guarded self
  if b1
  then
    if self.round = 4#u8
    then
      let r ← groups.run.KeyGen.certify self b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (groups.run.Next.Certified val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          groups.run.Next (core.convert.FromSame Abort) residual
    else
      let (r, self1) ← groups.run.KeyGen.step self b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← self1.round + 1#u8
        ok (core.result.Result.Ok (groups.run.Next.Round
          { self1 with round := i } val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          groups.run.Next (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Fault)

end rime_earned
