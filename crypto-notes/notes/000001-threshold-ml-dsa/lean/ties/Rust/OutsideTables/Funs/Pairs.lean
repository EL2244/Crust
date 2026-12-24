-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::pairs::ends]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.ends
  (a : Std.Usize) (b : Std.Usize) : Result (Array Std.U8 2#usize) := do
  if a < b
  then
    let i ← lift (UScalar.cast .U8 a)
    let i1 ← lift (UScalar.cast .U8 b)
    ok (Array.make 2#usize [ i, i1 ])
  else
    let i ← lift (UScalar.cast .U8 b)
    let i1 ← lift (UScalar.cast .U8 a)
    ok (Array.make 2#usize [ i, i1 ])

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::layer]: loop body 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.Pairs.layer_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (kid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v l
    let s ← lift (Array.to_slice kid)
    let s1 ← lift (Array.to_slice a)
    let a2 ← pairs.ends i l
    let s2 ← lift (Array.to_slice a2)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let a3 ← seed_engine.hash.short a1 (Rust.toStr "frazil-outside/layer") s3
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v1 l
    let v2 := index_mut_back a3
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::layer]: loop 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.Pairs.layer_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (kid : Array Std.U8 64#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, out1) => pairs.Pairs.layer_loop.body i a v kid iter1 out1)
    (iter, out)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::layer]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.layer
  (self : pairs.Pairs) (kid : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let i := alloc.vec.Vec.len self.keys
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) out
  let i1 := alloc.vec.Vec.len v1
  pairs.Pairs.layer_loop { start := 0#usize, «end» := i1 } self.me self.name
    self.keys kid out

/-- [outside_tables::pairs::HEAD]
    Source: 'outside-tables/src/pairs.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.pairs.HEAD : Result Std.Usize := profile.PROFILE_BYTES + 193#usize

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::encode]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.encode
  (self : pairs.Pairs) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.keys
  let i1 ← 32#usize * i
  let i2 ← pairs.HEAD
  let i3 ← i2 + i1
  let i4 ← i3 + 64#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i4
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let a ← profile.Profile.encode self.profile
  let s ← lift (Array.to_slice a)
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let i5 ← lift (UScalar.cast .U8 self.me)
  let v4 ← alloc.vec.Vec.push v3 i5
  let out2 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let s1 ← lift (Array.to_slice self.helpers)
  let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s1
  let out3 := deref_mut_back2 v6
  let (v7, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let s2 ← lift (Array.to_slice self.lists)
  let v8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v7 s2
  let out4 := deref_mut_back3 v8
  let (v9, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let s3 ← lift (Array.to_slice self.name)
  let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9 s3
  let out5 := deref_mut_back4 v10
  let (v11, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out5
  let s4 := alloc.vec.Vec.deref self.keys
  let s5 ← core.slice.SliceArray.as_flattened s4
  let v12 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v11 s5
  let out6 := deref_mut_back5 v12
  let v13 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out6
  let s6 := alloc.vec.Vec.deref v13
  let s7 ← lift (Array.to_slice (Array.make 1#usize [ s6 ]))
  let digest ← seed_engine.hash.digest (Rust.toStr "frazil-outside/pairs-stored") s7
  let (v14, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out6
  let s8 ← lift (Array.to_slice digest)
  let v15 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v14 s8
  ok (deref_mut_back6 v15)

/-- [outside_tables::pairs::tie]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.tie
  (lists : Array Std.U8 64#usize) (run : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice lists)
  let s1 ← lift (Array.to_slice run)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/tie") s2

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::tie]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.tie (self : pairs.Pairs) : Result (Array Std.U8 64#usize) := do
  pairs.tie self.lists self.name

/-- [outside_tables::pairs::ROUNDS]
    Source: 'outside-tables/src/pairs.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.pairs.ROUNDS : Std.Usize := 3#usize

/-- [outside_tables::pairs::BYTES]
    Source: 'outside-tables/src/pairs.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.pairs.BYTES : Std.Usize := 1568#usize

/-- [outside_tables::pairs::STACK]
    Source: 'outside-tables/src/pairs.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.pairs.STACK : Result Std.Usize := 1#usize <<< 13#i32

/-- [outside_tables::pairs::{impl core::ops::drop::Drop for outside_tables::pairs::Pairs}::drop]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.Insts.CoreOpsDropDrop.drop
  (self : pairs.Pairs) : Result pairs.Pairs := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.keys
  ok { self with keys := v }

/-- Trait implementation: [outside_tables::pairs::{impl core::ops::drop::Drop for outside_tables::pairs::Pairs}]
    Source: 'outside-tables/src/pairs.rs' -/
@[reducible]
def _root_.outside_tables.pairs.Pairs.Insts.CoreOpsDropDrop : core.ops.drop.Drop pairs.Pairs := {
  drop := pairs.Pairs.Insts.CoreOpsDropDrop.drop
}

/-- [outside_tables::pairs::lists]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.lists
  (p : profile.Profile) (helpers : Array Std.U8 64#usize) (kems : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let a ← profile.Profile.encode p
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice helpers)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, kems ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/lists") s2

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::profile]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.impl.profile
  (self : pairs.Pairs) : Result profile.Profile := do
  ok self.profile

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::helpers]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.impl.helpers
  (self : pairs.Pairs) : Result (Array Std.U8 64#usize) := do
  ok self.helpers

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::run]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.run (self : pairs.Pairs) : Result (Array Std.U8 64#usize) := do
  ok self.name

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::read]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.read
  (b : Slice Std.U8) :
  Result (core.result.Result pairs.Pairs seed_engine.Abort)
  := do
  let «at» ← pairs.HEAD
  let i := Slice.len b
  if i < «at»
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := profile.PROFILE_BYTES }
    let o ← profile.Profile.decode s
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some profile1 =>
      let i1 ← Slice.index_usize b profile.PROFILE_BYTES
      let me ← lift (UScalar.cast .Usize i1)
      let count ← profile.Profile.parties profile1
      let i2 ← 32#usize * count
      let «end» ← «at» + i2
      let i3 := Slice.len b
      let i4 ← «end» + 64#usize
      if i3 != i4
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        if me >= count
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b 
              { «end» }
          let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
          let a ←
            seed_engine.hash.digest (Rust.toStr "frazil-outside/pairs-stored") s2
          let s3 ← lift (Array.to_slice a)
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := «end» }
          let b1 ← seed_engine.hash.same s3 s4
          if b1
          then
            let a1 := Array.repeat 64#usize 0#u8
            let a2 := Array.repeat 64#usize 0#u8
            let a3 := Array.repeat 64#usize 0#u8
            let a4 := Array.repeat 32#usize 0#u8
            let v ←
              alloc.vec.from_elem (core.clone.CloneArray 32#usize
                core.clone.CloneU8) a4 count
            let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
            let i5 ← «at» - 192#usize
            let i6 ← «at» - 128#usize
            let s6 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := i5, «end» := i6 }
            let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
            let (s8, to_slice_mut_back1) ← lift (Array.to_slice_mut a2)
            let i7 ← «at» - 128#usize
            let i8 ← «at» - 64#usize
            let s9 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := i7, «end» := i8 }
            let s10 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 s9
            let (s11, to_slice_mut_back2) ← lift (Array.to_slice_mut a3)
            let i9 ← «at» - 64#usize
            let s12 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := i9, «end» := «at» }
            let s13 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s11 s12
            let (s14, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
            let (s15, as_flattened_mut_back) ←
              core.slice.SliceArray.as_flattened_mut s14
            let s16 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := «at», «end» }
            let s17 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s15 s16
            let a5 := to_slice_mut_back s7
            let a6 := to_slice_mut_back1 s10
            let a7 := to_slice_mut_back2 s13
            let s18 := as_flattened_mut_back s17
            let v1 := deref_mut_back s18
            ok (core.result.Result.Ok
              {
                profile := profile1,
                me,
                helpers := a5,
                lists := a6,
                «name» := a7,
                keys := v1
              })
          else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairs}::decode]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairs.decode
  (b : Slice Std.U8) :
  Result (core.result.Result pairs.Pairs seed_engine.Abort)
  := do
  pairs.Pairs.read b

/-- [outside_tables::pairs::apart]: loop body 1:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.apart_loop0_loop0.body
  (setup : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize setup j
    let v1 ← Slice.index_usize setup l
    let b ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
    ok (cont (iter1, out && b))

/-- [outside_tables::pairs::apart]: loop 1:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.apart_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (setup : Slice (alloc.vec.Vec Std.U8)) (out : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pairs.apart_loop0_loop0.body setup j iter1 out1)
    (iter, out)

/-- [outside_tables::pairs::apart]: loop body 2:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.apart_loop0_loop1.body
  (setup : Slice (alloc.vec.Vec Std.U8)) (kems : Slice (alloc.vec.Vec Std.U8))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let v ← Slice.index_usize setup j
    let v1 ← Slice.index_usize kems l
    let b ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
    ok (cont (iter1, out && b))

/-- [outside_tables::pairs::apart]: loop 2:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.apart_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (setup : Slice (alloc.vec.Vec Std.U8)) (kems : Slice (alloc.vec.Vec Std.U8))
  (out : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pairs.apart_loop0_loop1.body setup kems j iter1 out1)
    (iter, out)

/-- [outside_tables::pairs::apart]: loop body 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.apart_loop0.body
  (setup : Slice (alloc.vec.Vec Std.U8)) (kems : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      pairs.apart_loop0_loop0 { start := 0#usize, «end» := j } setup out j
    let i := Slice.len kems
    let out2 ←
      pairs.apart_loop0_loop1 { start := 0#usize, «end» := i } setup kems out1
        j
    ok (cont (iter1, out2))

/-- [outside_tables::pairs::apart]: loop 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.apart_loop0
  (iter : core.ops.range.Range Std.Usize)
  (setup : Slice (alloc.vec.Vec Std.U8)) (kems : Slice (alloc.vec.Vec Std.U8))
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pairs.apart_loop0.body setup kems iter1 out1)
    (iter, out)

/-- [outside_tables::pairs::apart]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.apart
  (setup : Slice (alloc.vec.Vec Std.U8)) (kems : Slice (alloc.vec.Vec Std.U8))
  :
  Result Bool
  := do
  let i := Slice.len setup
  pairs.apart_loop0 { start := 0#usize, «end» := i } setup kems true

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::new]: loop body 1:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.Pairing.new_loop0_loop0.body
  (kems : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some l =>
    let v ← Slice.index_usize kems j
    let v1 ← Slice.index_usize kems l
    let b ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
    ok (cont (iter1, good && b))

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::new]: loop 1:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.Pairing.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (good : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => pairs.Pairing.new_loop0_loop0.body kems j iter1
      good1)
    (iter, good)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::new]: loop body 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.Pairing.new_loop0.body
  (kems : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, good))
  | some j =>
    let v ← Slice.index_usize kems j
    let i := alloc.vec.Vec.len v
    let good1 ←
      pairs.Pairing.new_loop0_loop0 { start := 0#usize, «end» := j } kems (good
        && (i = pairs.BYTES)) j
    let v1 ← Slice.index_usize kems j
    let s := alloc.vec.Vec.deref v1
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1, good1))

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::new]: loop 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.Pairing.new_loop0
  (iter : core.ops.range.Range Std.Usize) (kems : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => pairs.Pairing.new_loop0.body kems iter1 all1
      good1)
    (iter, all, good)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::new]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairing.new
  (p : profile.Profile) (me : Std.Usize)
  (p1 : ((Slice (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec Std.U8))))
  (own : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (pairs.Pairing × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (kems, setup) := p1
  let count ← profile.Profile.parties p
  let b ← profile.Profile.valid p
  if b
  then
    if me >= count
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let i := Slice.len kems
      if i != count
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let v ← Slice.index_usize kems me
        let v1 ← ext.public_key own
        let b1 ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v v1
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let i1 ← count * pairs.BYTES
          let all := alloc.vec.Vec.with_capacity Std.U8 i1
          let (all1, good) ←
            pairs.Pairing.new_loop0 { start := 0#usize, «end» := count } kems
              all true
          if good
          then
            let i2 := Slice.len setup
            if i2 != p.m
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              let b2 ← pairs.apart setup kems
              if b2
              then
                let o ← seed_engine.setup.holders setup
                match o with
                | none => ok (core.result.Result.Err seed_engine.Abort.Order)
                | some helpers =>
                  let s := alloc.vec.Vec.deref all1
                  let lists ← pairs.lists p helpers s
                  let s1 ← lift (Array.to_slice fresh)
                  let s2 ← lift (Array.to_slice lists)
                  let i3 ← lift (UScalar.cast .U8 me)
                  let s3 ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
                  let s4 ←
                    lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
                  let a ←
                    seed_engine.hash.digest (Rust.toStr "frazil-outside/pairs-salt")
                      s4
                  let salt ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a
                  let a1 := Array.repeat 64#usize 0#u8
                  let a2 := Array.repeat 32#usize 0#u8
                  let v2 ←
                    alloc.vec.from_elem (core.clone.CloneArray 32#usize
                      core.clone.CloneU8) a2 count
                  let z ←
                    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) own
                  let z1 ←
                    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) fresh
                  let s5 ← lift (Array.to_slice salt)
                  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
                  ok (core.result.Result.Ok
                    ({
                       pairs :=
                         {
                           profile := p,
                           me,
                           helpers,
                           lists,
                           «name» := a1,
                           keys := v2
                         },
                       round := 1#usize,
                       kems := all1,
                       own := z,
                       fresh := z1,
                       salt
                     }, v3))
              else ok (core.result.Result.Err seed_engine.Abort.Order)
          else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::echo]: loop body 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.Pairing.echo_loop.body
  (self : pairs.Pairing) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (sends : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != self.pairs.me
    then
      let way ←
        if sends
        then
          do
          let i ← lift (UScalar.cast .U8 self.pairs.me)
          let i1 ← lift (UScalar.cast .U8 l)
          ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
        else
          do
          let i ← lift (UScalar.cast .U8 l)
          let i1 ← lift (UScalar.cast .U8 self.pairs.me)
          ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v l
      let s ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice way)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
      let a2 ← seed_engine.hash.short a1 (Rust.toStr "frazil-outside/pairs-echo") s2
      let s3 ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::echo]: loop 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.Pairing.echo_loop
  (self : pairs.Pairing) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (sends : Bool) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pairs.Pairing.echo_loop.body self a v sends iter1
      out1)
    (iter, out)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::echo]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairing.echo
  (self : pairs.Pairing) (sends : Bool) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.pairs.keys
  let i1 ← 32#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len self.pairs.keys
  pairs.Pairing.echo_loop self { start := 0#usize, «end» := i2 }
    self.pairs.name self.pairs.keys sends out

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::pair]: loop body 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.Pairing.pair_loop.body
  (me : Std.Usize) (a : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize)) (ciphertexts : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (formed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.U8 32#usize)) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, formed))
  | some l =>
    let i ← lift (UScalar.cast_fromBool .Usize (l > me))
    let i1 ← l - i
    let «at» ← pairs.BYTES * i1
    if l != me
    then
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let i2 ← «at» + pairs.BYTES
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) ciphertexts
          { start := «at», «end» := i2 }
      let o1 ← ext.decapsulate a1 s
      match o1 with
      | none => ok (cont (iter1, v, formed))
      | some theirs =>
        let a2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v l
        let mine ← lift (Array.to_slice a2)
        let a3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) theirs
        let theirs1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
        let (low, high) ←
          if me < l
          then ok (mine, theirs1)
          else ok (theirs1, mine)
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
        let a4 ← pairs.ends me l
        let s2 ← lift (Array.to_slice a4)
        let s3 ←
          lift (Array.to_slice (Array.make 4#usize [ s1, s2, low, high ]))
        let s4 ← seed_engine.hash.oracle (Rust.toStr "frazil-outside/pair") s3
        let (a5, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v l
        let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut a5)
        let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
        let formed1 ← formed + 1#usize
        let a6 := to_slice_mut_back s6
        let v1 := index_mut_back a6
        ok (cont (iter1, v1, formed1))
    else ok (cont (iter1, v, formed))

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::pair]: loop 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.Pairing.pair_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (z : zeroize.Zeroizing (Array Std.U8 64#usize)) (ciphertexts : Slice Std.U8)
  (formed : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, formed1) => pairs.Pairing.pair_loop.body me a z
      ciphertexts iter1 v1 formed1)
    (iter, v, formed)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::pair]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairing.pair
  (self : pairs.Pairing) (ciphertexts : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    pairs.Pairing)
  := do
  let count := alloc.vec.Vec.len self.pairs.keys
  let i := Slice.len ciphertexts
  let i1 ← count - 1#usize
  let i2 ← i1 * pairs.BYTES
  if i != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let (v, formed) ←
      pairs.Pairing.pair_loop { start := 0#usize, «end» := count }
        self.pairs.me self.pairs.name self.pairs.keys self.own ciphertexts
        1#usize
    let z ←
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.own
    if formed = count
    then
      let v1 ←
        pairs.Pairing.echo
          { self with pairs := { self.pairs with keys := v }, own := z } true
      ok (core.result.Result.Ok v1,
        { self with pairs := { self.pairs with keys := v }, own := z })
    else
      ok (core.result.Result.Err seed_engine.Abort.Malformed,
        { self with pairs := { self.pairs with keys := v }, own := z })

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::encapsulate]: loop body 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.Pairing.encapsulate_loop.body
  (me : Std.Usize) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.U8) × Bool) ((alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, out, good))
  | some l =>
    if l != me
    then
      let a1 := Array.repeat 32#usize 0#u8
      let coins ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
      let i ← lift (UScalar.cast .U8 me)
      let i1 ← lift (UScalar.cast .U8 l)
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z1
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
      let s2 ← lift (Array.to_slice a)
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
      let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
      let s5 ← seed_engine.hash.oracle (Rust.toStr "frazil-outside/pairs-coins") s4
      let (a4, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins
      let (s6, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
      let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
      let i2 ← pairs.BYTES * l
      let i3 ← l + 1#usize
      let i4 ← pairs.BYTES * i3
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i2, «end» := i4 }
      let a5 := index_mut_back s7
      let coins1 := deref_mut_back a5
      let a6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins1
      let o1 ← ext.encapsulate s8 a6
      match o1 with
      | none => ok (cont (iter1, v1, out, false))
      | some p =>
        let (ciphertext, secret) := p
        let s9 := alloc.vec.Vec.deref ciphertext
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
        let a7 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) secret
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v1 l
        let v2 := index_mut_back1 a7
        ok (cont (iter1, v2, out1, good))
    else ok (cont (iter1, v1, out, good))

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::encapsulate]: loop 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.Pairing.encapsulate_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U8) ×
    Bool)
  := do
  loop
    (fun (iter1, v2, out1, good1) => pairs.Pairing.encapsulate_loop.body me a
      v1 z z1 iter1 v2 out1 good1)
    (iter, v, out, good)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::encapsulate]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairing.encapsulate
  (self : pairs.Pairing) (salts : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    pairs.Pairing)
  := do
  let count := alloc.vec.Vec.len self.pairs.keys
  let i := Slice.len salts
  let i1 ← 64#usize * count
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i2 ← 64#usize * self.pairs.me
    let i3 ← 64#usize * self.pairs.me
    let i4 ← i3 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) salts { start := i2, «end» := i4 }
    let b ←
      Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s self.salt
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let s1 ← lift (Array.to_slice self.pairs.lists)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, salts ]))
      let a ← seed_engine.hash.digest (Rust.toStr "frazil-outside/pairs-name") s2
      let i5 ← count * pairs.BYTES
      let out := alloc.vec.Vec.with_capacity Std.U8 i5
      let (v, out1, good) ←
        pairs.Pairing.encapsulate_loop { start := 0#usize, «end» := count }
          self.pairs.me a self.pairs.keys self.kems self.own self.fresh out
          true
      let z ←
        zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.fresh
      if good
      then
        ok (core.result.Result.Ok out1,
          {
            self
              with
              pairs := { self.pairs with «name» := a, keys := v }, fresh := z
          })
      else
        ok (core.result.Result.Err seed_engine.Abort.Order,
          {
            self
              with
              pairs := { self.pairs with «name» := a, keys := v }, fresh := z
          })

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::step]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairing.step
  (self : pairs.Pairing) (reply : Slice Std.U8) :
  Result (core.result.Result (pairs.Pairing × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  match self.round.val with
  | 1 =>
    let (r, self1) ← pairs.Pairing.encapsulate self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (pairs.Pairing × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | 2 =>
    let (r, self1) ← pairs.Pairing.pair self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s
      let i ← self1.round + 1#usize
      ok (core.result.Result.Ok ({ self1 with round := i }, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (pairs.Pairing × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | _ => ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::pairs::{outside_tables::pairs::Pairing}::finish]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.Pairing.finish
  (self : pairs.Pairing) (reply : Slice Std.U8) :
  Result (core.result.Result pairs.Pairs seed_engine.Abort)
  := do
  if self.round != pairs.ROUNDS
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let v ← pairs.Pairing.echo self false
    let want ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i := Slice.len reply
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) want
    let i1 := alloc.vec.Vec.len v1
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) want
      let s := alloc.vec.Vec.deref v2
      let b ← seed_engine.hash.same s reply
      if b
      then ok (core.result.Result.Ok self.pairs)
      else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [outside_tables::pairs::relay]: loop body 1:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.relay_loop0_loop0.body
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let «at» ←
      if round = 1#usize
      then ok 0#usize
      else
        do
        let i ← lift (UScalar.cast_fromBool .Usize (v > j))
        let i1 ← v - i
        len * i1
    if round = 1#usize
    then
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) out v
      let v2 ← Slice.index_usize messages j
      let i ← «at» + len
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v2 { start := «at», «end» := i }
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let out1 := index_mut_back v3
      ok (cont (iter1, out1))
    else
      if v != j
      then
        let (v1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) out v
        let v2 ← Slice.index_usize messages j
        let i ← «at» + len
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v2 { start := «at», «end» := i }
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
        let out1 := index_mut_back v3
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [outside_tables::pairs::relay]: loop 1:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.relay_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (j : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => pairs.relay_loop0_loop0.body round messages len j
      iter1 out1)
    (iter, out)

/-- [outside_tables::pairs::relay]: loop body 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop_body]
def _root_.outside_tables.pairs.relay_loop0.body
  (round : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) seed_engine.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let len1 ←
      if round = 1#usize
      then ok len
      else do
           let i1 ← count - 1#usize
           len * i1
    if i != len1
    then ok (done (core.result.Result.Err seed_engine.Abort.Malformed))
    else
      let out1 ←
        pairs.relay_loop0_loop0 { start := 0#usize, «end» := count } round
          messages len out j
      ok (cont (iter1, out1))

/-- [outside_tables::pairs::relay]: loop 0:
    Source: 'outside-tables/src/pairs.rs' -/
@[rust_loop]
def _root_.outside_tables.pairs.relay_loop0
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (len : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  loop
    (fun (iter1, out1) => pairs.relay_loop0.body round messages count len iter1
      out1)
    (iter, out)

/-- [outside_tables::pairs::relay]:
    Source: 'outside-tables/src/pairs.rs' -/
def _root_.outside_tables.pairs.relay
  (p : profile.Profile) (round : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let count ← profile.Profile.parties p
  let b ← profile.Profile.valid p
  if b
  then
    let i := Slice.len messages
    if i != count
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if round = 0#usize
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        if round > pairs.ROUNDS
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let i1 ← round - 1#usize
          let len ←
            Array.index_usize
              (Array.make 3#usize [ 64#usize, pairs.BYTES, 32#usize ]) i1
          let out ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) count
          pairs.relay_loop0 { start := 0#usize, «end» := count } round messages
            count len out
  else ok (core.result.Result.Err seed_engine.Abort.Order)

end outside_tables
