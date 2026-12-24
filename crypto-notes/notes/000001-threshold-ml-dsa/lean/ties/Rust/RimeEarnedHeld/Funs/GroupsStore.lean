-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.GroupsClass
import Rust.RimeEarnedHeld.Funs.GroupsDraw
import Rust.RimeEarnedHeld.Funs.GroupsRests
import Rust.RimeEarnedHeld.Funs.GroupsSets
import Rust.RimeEarnedHeld.Funs.GroupsShamir
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::store::TAG]
    Source: 'rime-earned/src/groups/store.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.store.TAG : Std.Usize := 32#usize

/-- [rime_earned::groups::store::NAME]
    Source: 'rime-earned/src/groups/store.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.store.NAME : Std.Usize := 16#usize

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::keys]: loop body 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.Body.keys_loop.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != i
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v j
      let s ← lift (Array.to_slice a)
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, v1))
    else ok (cont (iter1, out))

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::keys]: loop 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.Body.keys_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (i : Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => groups.store.Body.keys_loop.body v i iter1 out1)
    (iter, out)

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::keys]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Body.keys
  (self : groups.store.Body) (i : Std.Usize) (room : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v := alloc.vec.Vec.with_capacity Std.U8 room
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 := self.pairs
  let i1 := alloc.vec.Vec.len v1
  groups.store.Body.keys_loop { start := 0#usize, «end» := i1 } v1 i out

/-- [rime_earned::groups::store::size]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.size («class» : groups.class.Class) : Result Std.Usize := do
  let i ← groups.class.Class.n «class»
  let i1 ← groups.class.Class.seeds «class»
  let i2 ← i + i1
  let i3 ← 32#usize * i2
  let i4 ← groups.class.Class.l «class»
  let i5 ← 640#usize * i4
  let i6 ← i3 + i5
  let i7 ← i6 + 64#usize
  let i8 ← i7 + groups.store.TAG
  i8 + groups.store.NAME

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::bytes]: loop body 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.Body.bytes_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v j
    let s ← lift (Array.to_slice a)
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    ok (cont (iter1, v2))

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::bytes]: loop 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.Body.bytes_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => groups.store.Body.bytes_loop0.body v iter1 v2)
    (iter, v1)

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::bytes]: loop body 1:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.Body.bytes_loop1.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) w l
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← 640#usize * l
    let i1 ← «at» + i
    let s1 ← mldsa.encode.pack a 20#u32 s i1
    let v1 := deref_mut_back s1
    ok (cont (iter1, w, v1))

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::bytes]: loop 1:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.Body.bytes_loop1
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (v : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w1, v1) => groups.store.Body.bytes_loop1.body «at» iter1 w1
      v1)
    (iter, w, v)

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::bytes]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Body.bytes
  (self : groups.store.Body) («class» : groups.class.Class) (i : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i1 ← groups.store.size «class»
  let out ← groups.store.Body.keys self i i1
  let a := self.seeds.own
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let v1 := self.seeds.shared
  let i2 := alloc.vec.Vec.len v1
  let v2 ← groups.store.Body.bytes_loop0 { start := 0#usize, «end» := i2 } v1 v
  let «at» := alloc.vec.Vec.len v2
  let i3 ← groups.class.Class.l «class»
  let i4 ← 640#usize * i3
  let i5 ← «at» + i4
  let v3 ← alloc.vec.Vec.resize core.clone.CloneU8 v2 i5 0#u8
  let i6 ← groups.class.Class.l «class»
  let v4 ←
    groups.store.Body.bytes_loop1 { start := 0#usize, «end» := i6 } self.share
      v3 «at»
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.drawn ()
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s1
  ok v5

/-- [rime_earned::groups::store::tag]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.tag
  («name» : Array Std.U8 64#usize) (i : Std.Usize) (body : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 115#u8, 116#u8, 111#u8, 114#u8, 101#u8 ]))
  let i1 ← groups.draw.hx s
  let s1 ← lift (Array.to_slice «name»)
  let i2 ← groups.draw.Input.part i1 s1
  let i3 ← lift (UScalar.cast .U16 i)
  let a ← lift (core.num.U16.to_le_bytes i3)
  let s2 ← lift (Array.to_slice a)
  let i4 ← groups.draw.Input.part i2 s2
  let i5 ← groups.draw.Input.part i4 body
  groups.draw.Input.secret 32#usize i5

/-- [rime_earned::groups::store::zero]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.zero (x : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub x 1#u32)
  i >>> 31#i32

/-- [rime_earned::groups::store::unfit]: loop body 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.unfit_loop.body
  (x : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», any))
  | some c =>
    let i ← Array.index_usize x c
    let i1 ← i >>> 20#i32
    let i2 ← Array.index_usize x c
    let i3 ← lift (core.num.U32.wrapping_add i2 3#u32)
    let i4 ← i3 >>> 20#i32
    let i5 ← lift (i1 ||| i4)
    let over1 ← lift («over» ||| i5)
    let i6 ← Array.index_usize x c
    let any1 ← lift (any ||| i6)
    ok (cont (iter1, over1, any1))

/-- [rime_earned::groups::store::unfit]: loop 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.unfit_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 256#usize)
  («over» : Std.U32) (any : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, over1, any1) => groups.store.unfit_loop.body x iter1 over1
      any1)
    (iter, «over», any)

/-- [rime_earned::groups::store::unfit]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.unfit (x : Array Std.U32 256#usize) : Result Std.U32 := do
  let («over», any) ←
    groups.store.unfit_loop { start := 0#usize, «end» := 256#usize } x 0#u32
      0#u32
  let i ← groups.store.zero any
  ok («over» ||| i)

/-- [rime_earned::groups::store::equal]: loop body 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.equal_loop.body
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (d : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some x =>
    let i ← Array.index_usize a x
    let i1 ← Array.index_usize b x
    let i2 ← lift (i ^^^ i1)
    let d1 ← lift (d ||| i2)
    ok (cont (iter1, d1))

/-- [rime_earned::groups::store::equal]: loop 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (b : Array Std.U8 32#usize) (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => groups.store.equal_loop.body a b iter1 d1)
    (iter, d)

/-- [rime_earned::groups::store::equal]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.equal
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) :
  Result Std.U32
  := do
  let d ←
    groups.store.equal_loop { start := 0#usize, «end» := 32#usize } a b 0#u8
  let i ← lift (core.convert.num.FromU32U8.from d)
  groups.store.zero i

/-- [rime_earned::groups::store::repeated]: loop body 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.repeated_loop.body
  (keys : Slice (Array Std.U8 32#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some l =>
    let a ← Slice.index_usize keys j
    let a1 ← Slice.index_usize keys l
    let i ← groups.store.equal a a1
    let any1 ← lift (any ||| i)
    ok (cont (iter1, any1))

/-- [rime_earned::groups::store::repeated]: loop 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.repeated_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (j : Std.Usize) (any : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => groups.store.repeated_loop.body keys j iter1 any1)
    (iter, any)

/-- [rime_earned::groups::store::repeated]:
    Source: 'rime-earned/src/groups/store.rs' -/
@[reducible]
def _root_.rime_earned.groups.store.repeated
  (keys : Slice (Array Std.U8 32#usize)) (j : Std.Usize) : Result Std.U32 := do
  groups.store.repeated_loop { start := 0#usize, «end» := j } keys j 0#u32

/-- [rime_earned::groups::store::fit]: loop body 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.fit_loop0.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let i ← groups.store.unfit a
    let bad1 ← lift (bad ||| i)
    ok (cont (iter1, bad1))

/-- [rime_earned::groups::store::fit]: loop 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.fit_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => groups.store.fit_loop0.body v iter1 bad1)
    (iter, bad)

/-- [rime_earned::groups::store::fit]: loop body 1:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.fit_loop1.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let s := alloc.vec.Vec.deref v
    let i ← groups.store.repeated s j
    let bad1 ← lift (bad ||| i)
    ok (cont (iter1, bad1))

/-- [rime_earned::groups::store::fit]: loop 1:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.fit_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => groups.store.fit_loop1.body v iter1 bad1)
    (iter, bad)

/-- [rime_earned::groups::store::fit]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.fit (body : groups.store.Body) : Result Bool := do
  let v := body.share
  let i := alloc.vec.Vec.len v
  let bad ← groups.store.fit_loop0 { start := 0#usize, «end» := i } v 0#u32
  let i1 := alloc.vec.Vec.len body.pairs
  let bad1 ←
    groups.store.fit_loop1 { start := 0#usize, «end» := i1 } body.pairs bad
  let i2 ← core.hint.black_box bad1
  ct.open core.core.marker.CopyBool (i2 = 0#u32)

/-- [rime_earned::groups::store::own_key]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.own_key
  (gid : Array Std.U8 64#usize) (i : Std.Usize) (body : groups.store.Body) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 111#u8, 119#u8, 110#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice gid)
  let f1 ← frame.Framed.part f s1
  let i1 ← lift (UScalar.cast .U16 i)
  let f2 ← frame.Framed.word f1 i1
  let v := body.pairs
  let i2 := alloc.vec.Vec.len v
  let i3 ← 32#usize * i2
  let w ← groups.store.Body.keys body i i3
  let s2 := alloc.vec.Vec.deref w
  let f3 ← frame.Framed.part f2 s2
  frame.Framed.secret 32#usize f3

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::held]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.held
  (self : groups.store.Store) (row : params.Row) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 104#u8, 101#u8, 108#u8, 100#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice self.gid)
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U16 self.i)
  let f2 ← frame.Framed.word f1 i
  let s2 ← lift (Array.to_slice self.source.sid)
  let f3 ← frame.Framed.part f2 s2
  let s3 ← lift (Array.to_slice self.source.salt)
  let x ← frame.Framed.part f3 s3
  let a := self.own
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let f4 ← frame.Framed.part x s4
  let v ← groups.class.Class.numbers self.source.class
  let s5 := alloc.vec.Vec.deref v
  let f5 ← frame.Framed.part f4 s5
  let v1 ← params.Row.record row
  let s6 := alloc.vec.Vec.deref v1
  let f6 ← frame.Framed.part f5 s6
  frame.Framed.secret 32#usize f6

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::sound]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.sound
  (self : groups.store.Store) (row : params.Row) : Result Bool := do
  let bytes ← groups.store.Body.bytes self.body self.source.class self.i
  let s := alloc.vec.Vec.deref bytes
  let w ← groups.store.tag self.name self.i s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a := self.tag
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let tagged ← capped.wipe.same s1 s2
  let b ← groups.store.fit self.body
  if b
  then
    if tagged
    then
      let w1 ← groups.store.Store.held self row
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
      let a1 := self.seal
      let s4 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      capped.wipe.same s3 s4
    else ok false
  else ok false

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::serves]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.serves
  (self : groups.store.Store) (g : group.Group) (i : Std.U16) :
  Result Bool
  := do
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  if i1 = self.i
  then
    let s ← lift (Array.to_slice g.gid)
    let s1 ← lift (Array.to_slice self.gid)
    let b ← capped.wipe.same s s1
    if b
    then groups.store.Store.sound self g.row
    else ok false
  else ok false

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::owns]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.owns (self : groups.store.Store) : Result Bool := do
  let w ← groups.store.own_key self.gid self.i self.body
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a := self.own
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  capped.wipe.same s s1

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::paired]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.paired
  (self : groups.store.Store) (g : group.Group) (i : Std.U16) :
  Result Bool
  := do
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let (g1, named) ←
    if i1 = self.i
    then
      do
      let s ← lift (Array.to_slice g.gid)
      let s1 ← lift (Array.to_slice self.gid)
      let named1 ← capped.wipe.same s s1
      ok (g, named1)
    else ok (g, false)
  if named
  then
    let b ← groups.store.Store.owns self
    if b
    then
      let w ← groups.store.Store.held self g1.row
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let a := self.seal
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      capped.wipe.same s s1
    else ok false
  else ok false

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::own]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.impl.own
  (self : groups.store.Store) : Result (Array Std.U8 32#usize) := do
  let a := self.own
  ok a

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::pair]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.pair
  (self : groups.store.Store) (l : Std.U16) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let i ← lift (UScalar.cast .U16 self.i)
  let v := self.body.pairs
  let i1 ← lift (core.convert.num.FromUsizeU16.from l)
  let key ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) v i1
  let (low, high) ← if i < l
                    then ok (i, l)
                    else ok (l, i)
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 97#u8, 105#u8, 114#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice self.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 low
  let f3 ← frame.Framed.word f2 high
  let s2 ← lift (Array.to_slice key)
  let f4 ← frame.Framed.part f3 s2
  frame.Framed.secret 32#usize f4

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::form]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.form
  (self : groups.store.Store) (g : group.Group) (i : Std.U16) (set : Std.U64) :
  Result (core.result.Result signer.Formed Abort)
  := do
  let b ← groups.store.Store.serves self g i
  if b
  then
    let i1 ← lift (UScalar.cast .U32 set)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
    let o ← groups.rests.Source.sums self.source self.i self.body.seeds s
    match o with
    | none => ok (core.result.Result.Err Abort.Nobody)
    | some x =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let i2 ← groups.rests.FINE
      let s2 ← groups.rests.Source.round self.source s1 i2
      let v := deref_mut_back s2
      let s3 := alloc.vec.Vec.deref v
      let b1 ← test.in_range g.row s3
      let b2 ← ct.open core.core.marker.CopyBool b1
      if b2
      then
        let i3 ← lift (UScalar.cast .U32 set)
        let v1 ← groups.sets.members i3
        let s4 := alloc.vec.Vec.deref v1
        let weight ← groups.shamir.weight s4 self.i 0#usize
        let v2 := self.body.share
        let s5 := alloc.vec.Vec.deref v2
        let w ← groups.shamir.scaled s5 weight
        ok (core.result.Result.Ok { rest := v, answer := w })
      else ok (core.result.Result.Err Abort.Nobody)
  else ok (core.result.Result.Err Abort.Nobody)

end rime_earned
