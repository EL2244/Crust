-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.LargeEngineKeys.Funs.Keys
import Rust.LargeEngineKeys.Funs.Setup
import Rust.LargeEngineKeys.Funs.ZeroizeSrcLib
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::groups::ROUNDS]
    Source: 'large-engine/src/groups.rs' -/
@[global_simps, irreducible] def _root_.large_engine.groups.ROUNDS : Std.Usize := 3#usize

/-- [large_engine::groups::STACK]
    Source: 'large-engine/src/groups.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.groups.STACK : Result Std.Usize := 1#usize <<< 13#i32

/-- [large_engine::groups::roles]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.roles
  (g : Array Std.U8 3#usize) : Result (Array Std.Usize 3#usize) := do
  let i ← Array.index_usize g 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Array.index_usize g 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← i1 + i3
  let i5 ← Array.index_usize g 2#usize
  let i6 ← lift (UScalar.cast .Usize i5)
  let i7 ← i4 + i6
  let first ← i7 % 3#usize
  let i8 ← Array.index_usize g first
  let i9 ← lift (UScalar.cast .Usize i8)
  let i10 ← first + 1#usize
  let i11 ← i10 % 3#usize
  let i12 ← Array.index_usize g i11
  let i13 ← lift (UScalar.cast .Usize i12)
  let i14 ← first + 2#usize
  let i15 ← i14 % 3#usize
  let i16 ← Array.index_usize g i15
  let i17 ← lift (UScalar.cast .Usize i16)
  ok (Array.make 3#usize [ i9, i13, i17 ])

/-- [large_engine::groups::carried]: loop body 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.carried_loop.body
  (me : Std.Usize) (sends : Bool) (all : alloc.vec.Vec (Array Std.U8 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i
    let a1 ← groups.roles a
    let maker ← Array.index_usize a1 0#usize
    let third ← Array.index_usize a1 2#usize
    let maker1 ← if sends
                 then ok maker
                 else ok third
    if maker1 = me
    then
      let i1 ← maker + third
      let i2 ← i1 - me
      let (v, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) out i2
      let v1 ← alloc.vec.Vec.push v i
      let out1 := index_mut_back v1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::groups::carried]: loop 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.carried_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (sends : Bool)
  (all : alloc.vec.Vec (Array Std.U8 3#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1) => groups.carried_loop.body me sends all iter1 out1)
    (iter, out)

/-- [large_engine::groups::carried]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.carried
  (n : Std.Usize) (me : Std.Usize) (sends : Bool) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  let all ← groups.of n me
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize)
      (alloc.vec.Vec.new Std.Usize) n
  let i := alloc.vec.Vec.len all
  groups.carried_loop { start := 0#usize, «end» := i } me sends all out

/-- [large_engine::groups::{large_engine::groups::Setup}::new]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.Setup.new
  (keys1 : keys.Keys) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (groups.Setup × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let b ← alloc.vec.Vec.is_empty Global keys1.groups
  if b
  then
    let b1 ← points.Terms.whole keys1.terms
    if b1
    then
      let s ← lift (Array.to_slice fresh)
      let b2 ← keys.blank s
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let s1 ← lift (Array.to_slice fresh)
        let s2 ← lift (Array.to_slice keys1.name)
        let i ← lift (UScalar.cast .U8 keys1.me)
        let s3 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
        let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
        let a ← seed_engine.hash.digest (Rust.toStr "large-engine/group-salt") s4
        let salt ←
          ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
        let i1 ← 32#usize * keys1.terms.n
        let v := alloc.vec.Vec.with_capacity Std.U8 i1
        let held ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
        let k ← keys.Keys.Insts.CoreCloneClone.clone keys1
        let s5 ← lift (Array.to_slice salt)
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
        ok (core.result.Result.Ok
          ({ keys := k, round := 1#usize, salt, held, without := 0#u64 }, v1))
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::groups::{large_engine::groups::Setup}::pads]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.Setup.pads
  (self : groups.Setup) («from» : Std.Usize) («to» : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let i ← «from» + «to»
  let i1 ← i - self.keys.me
  let pair ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.keys.pairs i1
  let s ← lift (Array.to_slice self.keys.name)
  let i2 ← lift (UScalar.cast .U8 «from»)
  let i3 ← lift (UScalar.cast .U8 «to»)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.prf pair (Rust.toStr "large-engine/group-send") s2

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop body 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.echo_loop0.body
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) «from» j
    let i := alloc.vec.Vec.len v
    let i1 ← 32#usize * i
    let at1 ← «at» + i1
    ok (cont (iter1, at1))

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.echo_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => groups.Setup.echo_loop0.body «from» iter1 at1)
    (iter, «at»)

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop body 3:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.echo_loop1_loop0_loop0.body
  (padded : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some k =>
    let i ← «at» + k
    let i1 ← Slice.index_usize padded i
    let i2 ← Array.index_usize key k
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update key k i3
    ok (cont (iter1, a))

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop 3:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.echo_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (padded : Slice Std.U8)
  («at» : Std.Usize) (key : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, key1) => groups.Setup.echo_loop1_loop0_loop0.body padded «at»
      iter1 key1)
    (iter, key)

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop body 2:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.echo_loop1_loop0.body
  (padded : Slice Std.U8) («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) («at» : Std.Usize)
  (pads : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Std.Usize × mldsa.keccak.Stream) ((alloc.vec.Vec (Array
    Std.U8 32#usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, «at»))
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) «from» j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let (key, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i1
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut key)
    let (pads1, s1) ← mldsa.keccak.Stream.squeeze pads s
    let key1 := to_slice_mut_back s1
    let key2 ←
      groups.Setup.echo_loop1_loop0_loop0
        { start := 0#usize, «end» := 32#usize } padded «at» key1
    let at1 ← «at» + 32#usize
    let v2 := index_mut_back key2
    ok (cont (iter1, v2, at1, pads1))

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop 2:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.echo_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (padded : Slice Std.U8)
  («at» : Std.Usize) («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (j : Std.Usize) (pads : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, at1, pads1) => groups.Setup.echo_loop1_loop0.body padded
      «from» j iter1 v1 at1 pads1)
    (iter, v, «at», pads)

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop body 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.echo_loop1.body
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.U8 256#usize) (me : Std.Usize)
  («name» : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (i3 : Std.Usize)
  (a2 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (i4 : Std.U64) (padded : Slice Std.U8)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some j =>
    let pads ←
      groups.Setup.pads
        {
          keys :=
            {
              terms := { n, f := i, slots := i1, base := i2, numbers := a },
              me,
              «name»,
              holders := a1,
              pairs := v,
              groups := v1
            },
          round := i3,
          salt := a2,
          held := z,
          without := i4
        } j me
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) «from» j
    let i5 := alloc.vec.Vec.len v2
    let (v3, at1) ←
      groups.Setup.echo_loop1_loop0 { start := 0#usize, «end» := i5 } v1 padded
        «at» «from» j pads
    ok (cont (iter1, v3, at1))

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.echo_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.U8 256#usize)
  (me : Std.Usize) («name» : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (i3 : Std.Usize)
  (a2 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (i4 : Std.U64) (padded : Slice Std.U8) («at» : Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v2, at1) => groups.Setup.echo_loop1.body n i i1 i2 a me «name»
      a1 v i3 a2 z i4 padded «from» iter1 v2 at1)
    (iter, v1, «at»)

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop body 4:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.echo_loop2.body
  (n : Std.Usize) (me : Std.Usize) («name» : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (all : alloc.vec.Vec (Array Std.U8 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 64#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hashes)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice «name»)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i
    let s2 ← lift (Array.to_slice a1)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let one ← seed_engine.hash.digest (Rust.toStr "large-engine/group-hash") s3
    let i1 ← Array.index_usize g 0#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← lift (UScalar.cast_fromBool .Usize (i2 = me))
    let i4 ← Array.index_usize g i3
    let a2 ← lift (UScalar.cast .Usize i4)
    let i5 ← Array.index_usize g 2#usize
    let i6 ← lift (UScalar.cast .Usize i5)
    let i7 ← lift (UScalar.cast_fromBool .Usize (i6 = me))
    let i8 ← 2#usize - i7
    let i9 ← Array.index_usize g i8
    let b ← lift (UScalar.cast .Usize i9)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        hashes
    let i10 ← a2 * n
    let i11 ← i10 + b
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) v1 i11
    let v2 := index_mut_back one
    let hashes1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        hashes1
    let i12 ← b * n
    let i13 ← i12 + a2
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) v3 i13
    let v4 := index_mut_back1 one
    let hashes2 := deref_mut_back1 v4
    ok (cont (iter1, hashes2))

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop 4:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.echo_loop2
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (me : Std.Usize)
  («name» : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (all : alloc.vec.Vec (Array Std.U8 3#usize))
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, hashes1) => groups.Setup.echo_loop2.body n me «name» v all
      iter1 hashes1)
    (iter, hashes)

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop body 5:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.echo_loop3.body
  (n : Std.Usize) (me : Std.Usize) («name» : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, out))
  | some l =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        hashes
    let i ← l * n
    let i1 ← l + 1#usize
    let i2 ← i1 * n
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 64#usize)) v1 { start := i, «end» := i2 }
    let row ← core.slice.SliceArray.as_flattened s
    let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize l me
    let low ← 64#usize * i3
    let i4 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize l me
    let high ← 64#usize * i4
    if l != me
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) row
          { «end» := low }
      let i5 ← low + 64#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) row
          { start := i5, «end» := high }
      let i6 ← high + 64#usize
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) row
          { start := i6 }
      let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
      let a ← seed_engine.hash.digest (Rust.toStr "large-engine/group-both") s4
      let both ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let pair ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v l
      let s5 ← lift (Array.to_slice «name»)
      let i7 ← lift (UScalar.cast .U8 me)
      let i8 ← lift (UScalar.cast .U8 l)
      let s6 ← lift (Array.to_slice (Array.make 2#usize [ i7, i8 ]))
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) both
      let s7 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let s8 ← lift (Array.to_slice (Array.make 3#usize [ s5, s6, s7 ]))
      let a2 ← seed_engine.hash.short pair (Rust.toStr "large-engine/group-echo") s8
      let s9 ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
      let s10 ← lift (Array.to_slice «name»)
      let i9 ← lift (UScalar.cast .U8 l)
      let i10 ← lift (UScalar.cast .U8 me)
      let s11 ← lift (Array.to_slice (Array.make 2#usize [ i9, i10 ]))
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) both
      let s12 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
      let s13 ← lift (Array.to_slice (Array.make 3#usize [ s10, s11, s12 ]))
      let a4 ←
        seed_engine.hash.short pair (Rust.toStr "large-engine/group-echo") s13
      let expected ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a4
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let a5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) expected
      let s14 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s14
      let z1 := deref_mut_back v3
      ok (cont (iter1, z1, out1))
    else ok (cont (iter1, z, out))

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]: loop 5:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.echo_loop3
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (me : Std.Usize)
  («name» : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (hashes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1, out1) => groups.Setup.echo_loop3.body n me «name» v hashes
      iter1 z1 out1)
    (iter, z, out)

/-- [large_engine::groups::{large_engine::groups::Setup}::echo]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.Setup.echo
  (self : groups.Setup) (padded : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    groups.Setup)
  := do
  let all ← groups.of self.keys.terms.n self.keys.me
  let «from» ← groups.carried self.keys.terms.n self.keys.me false
  let «at» ←
    groups.Setup.echo_loop0 { start := 0#usize, «end» := self.keys.terms.n }
      0#usize «from»
  let i := Slice.len padded
  if i != «at»
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let v ←
      groups.Setup.echo_loop1 { start := 0#usize, «end» := self.keys.terms.n }
        self.keys.terms.n self.keys.terms.f self.keys.terms.slots
        self.keys.terms.base self.keys.terms.numbers self.keys.me
        self.keys.name self.keys.holders self.keys.pairs self.keys.groups
        self.round self.salt self.held self.without padded 0#usize «from»
    let a := Array.repeat 64#usize 0#u8
    let i1 ← self.keys.terms.n * self.keys.terms.n
    let v1 ←
      alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
        i1
    let hashes ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes))) v1
    let i2 ← 32#usize * self.keys.terms.n
    let out := alloc.vec.Vec.with_capacity Std.U8 i2
    let i3 := alloc.vec.Vec.len all
    let hashes1 ←
      groups.Setup.echo_loop2 { start := 0#usize, «end» := i3 }
        self.keys.terms.n self.keys.me self.keys.name v all hashes
    let (z, out1) ←
      groups.Setup.echo_loop3 { start := 0#usize, «end» := self.keys.terms.n }
        self.keys.terms.n self.keys.me self.keys.name self.keys.pairs 
        self.held hashes1 out
    ok (core.result.Result.Ok out1,
      { self with keys := { self.keys with groups := v }, held := z })

/-- [large_engine::groups::{large_engine::groups::Setup}::make]: loop body 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.make_loop0.body
  (me : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (all : alloc.vec.Vec (Array Std.U8 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i
    let a2 ← groups.roles a1
    let maker ← Array.index_usize a2 0#usize
    let next ← Array.index_usize a2 1#usize
    let third ← Array.index_usize a2 2#usize
    if third != me
    then
      let i1 ← maker + next
      let i2 ← i1 - me
      let pair ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v i2
      let s ← lift (Array.to_slice a)
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 3#usize)) all i
      let s1 ← lift (Array.to_slice a3)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
      let a4 ← seed_engine.hash.short pair (Rust.toStr "large-engine/group-key") s2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 i
      let v2 := index_mut_back a4
      ok (cont (iter1, v2))
    else ok (cont (iter1, v1))

/-- [large_engine::groups::{large_engine::groups::Setup}::make]: loop 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.make_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (all : alloc.vec.Vec (Array Std.U8 3#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, v2) => groups.Setup.make_loop0.body me a v all iter1 v2)
    (iter, v1)

/-- [large_engine::groups::{large_engine::groups::Setup}::make]: loop body 2:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.make_loop1_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  («to» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pad : zeroize.Zeroizing (Array Std.U8 32#usize))
  (pads : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize)) ×
    mldsa.keccak.Stream) ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
    Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, pad))
  | some i =>
    let i1 ← i % 32#usize
    let (pad1, pads1) ←
      if i1 = 0#usize
      then
        do
        let (a, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) pad
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
        let (pads2, s1) ← mldsa.keccak.Stream.squeeze pads s
        let a1 := index_mut_back s1
        let pad2 := deref_mut_back a1
        ok (pad2, pads2)
      else ok (pad, pads)
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) «to» v1
    let i2 ← i / 32#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i2
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i3
    let i4 ← i % 32#usize
    let i5 ← Array.index_usize a i4
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pad1
    let i6 ← i % 32#usize
    let i7 ← Array.index_usize a1 i6
    let i8 ← lift (i5 ^^^ i7)
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1, pad1, pads1))

/-- [large_engine::groups::{large_engine::groups::Setup}::make]: loop 2:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.make_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  («to» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (out : alloc.vec.Vec Std.U8)
  (pad : zeroize.Zeroizing (Array Std.U8 32#usize)) (v1 : Std.Usize)
  (pads : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, out1, pad1, pads1) => groups.Setup.make_loop1_loop0.body v
      «to» v1 iter1 out1 pad1 pads1)
    (iter, out, pad, pads)

/-- [large_engine::groups::{large_engine::groups::Setup}::make]: loop body 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.Setup.make_loop1.body
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.U8 256#usize) (me : Std.Usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (i3 : Std.Usize)
  (a3 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (i4 : Std.U64) («to» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pad : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))) (alloc.vec.Vec
    Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v2 =>
    let pads ←
      groups.Setup.pads
        {
          keys :=
            {
              terms := { n, f := i, slots := i1, base := i2, numbers := a },
              me,
              «name» := a1,
              holders := a2,
              pairs := v,
              groups := v1
            },
          round := i3,
          salt := a3,
          held := z,
          without := i4
        } me v2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) «to» v2
    let i5 := alloc.vec.Vec.len v3
    let i6 ← 32#usize * i5
    let (out1, pad1) ←
      groups.Setup.make_loop1_loop0 { start := 0#usize, «end» := i6 } v1 «to»
        out pad v2 pads
    ok (cont (iter1, out1, pad1))

/-- [large_engine::groups::{large_engine::groups::Setup}::make]: loop 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.Setup.make_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.U8 256#usize)
  (me : Std.Usize) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (i3 : Std.Usize)
  (a3 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (i4 : Std.U64) («to» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (out : alloc.vec.Vec Std.U8)
  (pad : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, pad1) => groups.Setup.make_loop1.body n i i1 i2 a me a1
      a2 v v1 i3 a3 z i4 «to» iter1 out1 pad1)
    (iter, out, pad)

/-- [large_engine::groups::{large_engine::groups::Setup}::make]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.Setup.make
  (self : groups.Setup) (salts : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    groups.Setup)
  := do
  let i := Slice.len salts
  let i1 ← 64#usize * self.keys.terms.n
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i2 ← 64#usize * self.keys.me
    let i3 ← 64#usize * self.keys.me
    let i4 ← i3 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) salts { start := i2, «end» := i4 }
    let b ←
      Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s self.salt
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let s1 ← lift (Array.to_slice self.keys.name)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, salts ]))
      let a ← seed_engine.hash.digest (Rust.toStr "large-engine/group-name") s2
      let all ← groups.of self.keys.terms.n self.keys.me
      let «to» ← groups.carried self.keys.terms.n self.keys.me true
      let a1 := Array.repeat 32#usize 0#u8
      let i5 := alloc.vec.Vec.len all
      let v ←
        alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
          a1 i5
      let i6 := alloc.vec.Vec.len all
      let v1 ←
        groups.Setup.make_loop0 { start := 0#usize, «end» := i6 } self.keys.me
          a self.keys.pairs v all
      let i7 := alloc.vec.Vec.len all
      let i8 ← 32#usize * i7
      let out := alloc.vec.Vec.with_capacity Std.U8 i8
      let a2 := Array.repeat 32#usize 0#u8
      let pad ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
      let out1 ←
        groups.Setup.make_loop1
          { start := 0#usize, «end» := self.keys.terms.n } self.keys.terms.n
          self.keys.terms.f self.keys.terms.slots self.keys.terms.base
          self.keys.terms.numbers self.keys.me a self.keys.holders
          self.keys.pairs v1 self.round self.salt self.held self.without «to»
          out pad
      ok (core.result.Result.Ok out1,
        { self with keys := { self.keys with «name» := a, groups := v1 } })

/-- [large_engine::groups::{large_engine::groups::Setup}::step]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.Setup.step
  (self : groups.Setup) (reply : Slice Std.U8) :
  Result (core.result.Result (groups.Setup × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  match self.round.val with
  | 1 =>
    let (r, self1) ← groups.Setup.make self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (groups.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | 2 =>
    let (r, self1) ← groups.Setup.echo self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (groups.Setup × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | _ => ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::groups::{large_engine::groups::Setup}::finish]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.Setup.finish
  (self : groups.Setup) (reply : Slice Std.U8) :
  Result (core.result.Result keys.Keys seed_engine.Abort)
  := do
  if self.round != groups.ROUNDS
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i := Slice.len reply
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.held
    let i1 := alloc.vec.Vec.len v
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.held
      let s := alloc.vec.Vec.deref v1
      let b ← seed_engine.hash.same s reply
      let good : Bool ←
        if b
        then ok true
        else do
             let i2 ← rule.GROUP_ECHO
             rule.off self.without i2
      if good
      then ok (core.result.Result.Ok self.keys)
      else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [large_engine::groups::relay]: loop body 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.relay_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  («to» : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some v =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) «to» v
    let i := alloc.vec.Vec.len v1
    let len ← 32#usize * i
    let i1 ← «at» + len
    let v2 ← Slice.index_usize messages j
    let i2 := alloc.vec.Vec.len v2
    let out1 ←
      if i1 <= i2
      then
        do
        let (v3, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) out v
        let v4 ← Slice.index_usize messages j
        let i3 ← «at» + len
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v4 { start := «at», «end» := i3 }
        let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
        ok (index_mut_back v5)
      else ok out
    let at1 ← «at» + len
    ok (cont (iter1, out1, at1))

/-- [large_engine::groups::relay]: loop 1:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.relay_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  («to» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => groups.relay_loop0_loop0.body messages j «to»
      iter1 out1 at1)
    (iter, out, «at»)

/-- [large_engine::groups::relay]: loop body 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop_body]
def _root_.large_engine.groups.relay_loop0.body
  (terms : points.Terms) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let «to» ← groups.carried terms.n j true
    let (out1, «at») ←
      groups.relay_loop0_loop0 { start := 0#usize, «end» := terms.n } messages
        out j «to» 0#usize
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    ok (cont (iter1, out1, good && (i = «at»)))

/-- [large_engine::groups::relay]: loop 0:
    Source: 'large-engine/src/groups.rs' -/
@[rust_loop]
def _root_.large_engine.groups.relay_loop0
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => groups.relay_loop0.body terms messages iter1
      out1 good1)
    (iter, out, good)

/-- [large_engine::groups::relay]:
    Source: 'large-engine/src/groups.rs' -/
def _root_.large_engine.groups.relay
  (terms : points.Terms) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  if round != 2#usize
  then setup.relay terms round messages
  else
    let b ← points.Terms.valid terms
    if b
    then
      let b1 ← points.Terms.whole terms
      if b1
      then
        let i := Slice.len messages
        if i != terms.n
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let out ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) terms.n
          let (out1, good) ←
            groups.relay_loop0 terms { start := 0#usize, «end» := terms.n }
              messages out true
          if good
          then ok (core.result.Result.Ok out1)
          else ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

end large_engine
