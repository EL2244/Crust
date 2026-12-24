-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Garble
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::view::phases]: loop body 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil.view.phases_loop.body
  (w : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← lift (UScalar.cast .U64 i1)
    let f ← moulin_core.field.Fq.reduce i2
    let i3 ← moulin_core.lift.phase f
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [frazil::view::phases]: loop 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop]
def _root_.frazil.view.phases_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U32)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => view.phases_loop.body w iter1 out1)
    (iter, out)

/-- [frazil::view::phases]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.phases (w : Slice Std.U32) : Result (alloc.vec.Vec Std.U16) := do
  let i := Slice.len w
  let out := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 := Slice.len w
  view.phases_loop { start := 0#usize, «end» := i1 } w out

/-- [frazil::view::times]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.times
  (group : key.Group) (v : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a := Array.repeat 256#usize 0#u32
  let x := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 v
  let s3 := as_flattened_mut_back s2
  let x1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice x1)
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut out)
  let s6 ← mldsa.ring.Matrix.times group.a s4 s5
  let out1 := to_slice_mut_back1 s6
  let s7 ← lift (Array.to_slice out1)
  let s8 ← core.slice.SliceArray.as_flattened s7
  alloc.slice.Slice.to_vec core.clone.CloneU32 s8

/-- [frazil::view::ZEROS]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.ZEROS : Std.Usize := 8#usize

/-- [frazil::view::xor]: loop body 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil.view.xor_loop.body
  (pad : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Slice.index_usize pad i
    let i2 ← Slice.index_usize bytes i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update bytes i i3
    ok (cont (iter1, s))

/-- [frazil::view::xor]: loop 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop]
def _root_.frazil.view.xor_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (pad : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => view.xor_loop.body pad iter1 bytes1)
    (iter, bytes)

/-- [frazil::view::xor]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.xor
  (bytes : Slice Std.U8) (pad : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len bytes
  view.xor_loop { start := 0#usize, «end» := i } bytes pad

/-- [frazil::view::cover]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.cover
  (label : Str) (parts : Slice (Slice Std.U8)) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len bytes
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← seed_engine.hash.oracle label parts
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let v2 := deref_mut_back1 s2
  let pad1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad1
  let s3 := alloc.vec.Vec.deref v3
  view.xor bytes s3

/-- [frazil::view::wrap]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.wrap
  (d : Array Std.U8 64#usize) (position : Std.Usize)
  (chain : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice chain)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  view.cover (Rust.toStr "frazil/body") s3 bytes

/-- [frazil::view::{impl core::cmp::PartialEq<frazil::view::Name> for frazil::view::Name}::eq]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.Name.Insts.CoreCmpPartialEqName.eq
  (self : view.Name) (other : view.Name) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.batch
      other.batch
  if b
  then ok (self.index = other.index)
  else ok false

/-- [frazil::view::lane_weight]: loop body 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil.view.lane_weight_loop.body
  (s : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some other =>
    if other != s
    then
      let i ← j + other
      let i1 ← i + 2#usize
      let i2 ← lift (UScalar.cast .U32 i1)
      let above1 ← mldsa.ring.mul above i2
      let i3 ← lift (UScalar.cast .U32 other)
      let i4 ← lift (UScalar.cast .U32 s)
      let i5 ← mldsa.ring.sub i3 i4
      let below1 ← mldsa.ring.mul below i5
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [frazil::view::lane_weight]: loop 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop]
def _root_.frazil.view.lane_weight_loop
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize) (j : Std.Usize)
  (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => view.lane_weight_loop.body s j iter1 above1
      below1)
    (iter, above, below)

/-- [frazil::view::lane_weight]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.lane_weight
  (p : profile.Profile) (s : Std.Usize) (j : Std.Usize) : Result Std.U32 := do
  let i ← profile.Profile.lanes p
  let (above, below) ←
    view.lane_weight_loop { start := 0#usize, «end» := i } s j 1#u32 1#u32
  let i1 ← seed_engine.fq.inverse below
  mldsa.ring.mul above i1

/-- [frazil::view::offsets]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.offsets
  (group : key.Group) : Result moulin_core.pick.OffsetTable := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      group.pk { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let rho1 := to_slice_mut_back s2
  let m ← moulin_core.fips.Matrix.expand rho1
  moulin_core.pick.OffsetTable.new m

/-- [frazil::view::chain]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.chain
  (first : Array Std.U8 64#usize) (j : Std.Usize) (key1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice first)
  let i ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, key1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil/chain") s2

/-- [frazil::view::formed]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.formed
  (p : profile.Profile) (first : Array Std.U8 64#usize) (index : Bool) :
  Result (Array Std.U8 64#usize)
  := do
  let b ← levers.Profile.pulls p levers.INDEX
  if b
  then
    let s ← lift (Array.to_slice first)
    let i ← lift (UScalar.cast_fromBool .U8 index)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    seed_engine.hash.digest (Rust.toStr "frazil/form") s2
  else ok first

/-- [frazil::view::{frazil::view::Name}::put]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.Name.put
  (self : view.Name) (bytes : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.batch
      { «end» := bytes }
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i ← lift (UScalar.cast .U16 self.index)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [frazil::view::list]: loop body 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil.view.list_loop.body
  (group : key.Group) (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (key.Group × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group, all))
  | some i =>
    let (a, _) ← Slice.index_usize positions i
    let s ← lift (Array.to_slice a)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    let b ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq group.profile.form
        profile.Form.Three
    if b
    then
      let (_, n) ← Slice.index_usize positions i
      let all2 ← view.Name.put n 64#usize all1
      ok (cont (iter1, all2))
    else ok (cont (iter1, all1))

/-- [frazil::view::list]: loop 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop]
def _root_.frazil.view.list_loop
  (iter : core.ops.range.Range Std.Usize) (group : key.Group)
  (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  (all : alloc.vec.Vec Std.U8) :
  Result (key.Group × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => view.list_loop.body group positions iter1 all1)
    (iter, all)

/-- [frazil::view::list]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.list
  (group : key.Group) (signers : Std.U32) (mu : Array Std.U8 64#usize)
  (coin : view.Name) (positions : Slice ((Array Std.U8 64#usize) × view.Name))
  :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len positions
  let i1 ← 130#usize * i
  let i2 ← 67#usize + i1
  let all := alloc.vec.Vec.with_capacity Std.U8 i2
  let all1 ← view.Name.put coin 64#usize all
  let i3 := Slice.len positions
  let i4 ← lift (UScalar.cast .U8 i3)
  let all2 ← alloc.vec.Vec.push all1 i4
  let i5 := Slice.len positions
  let (group1, all3) ←
    view.list_loop { start := 0#usize, «end» := i5 } group positions all2
  let s ← lift (Array.to_slice group1.kid)
  let a ← lift (core.num.U32.to_le_bytes signers)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice mu)
  let s3 := alloc.vec.Vec.deref all3
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  seed_engine.hash.digest (Rust.toStr "frazil/list") s4

/-- [frazil::view::step]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.step
  (d : Array Std.U8 64#usize) (count : Std.Usize) (challenges : Slice Std.U8)
  (reply : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 count)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ←
    lift (Array.to_slice (Array.make 4#usize [ s, s1, challenges, reply ]))
  seed_engine.hash.digest (Rust.toStr "frazil/step") s2

/-- [frazil::view::body_bytes]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.body_bytes (p : profile.Profile) : Result Std.Usize := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  let terms ← if b
              then 32#usize * p.t
              else garble.term_bytes p
  let i ← profile.Profile.bundles p
  let i1 ← seed_engine.wire.bytes i 23#usize
  terms + i1

/-- [frazil::view::rejected]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.rejected
  (chain : Array Std.U8 64#usize) (key1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice chain)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, key1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil/reject") s1

/-- [frazil::view::lock]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.lock
  (d : Array Std.U8 64#usize) (position : Std.Usize) (j : Std.Usize)
  (key1 : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let i1 ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, key1 ]))
  view.cover (Rust.toStr "frazil/lock") s2 bytes

/-- [frazil::view::kept]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.kept
  (chain : Array Std.U8 64#usize) (key1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice chain)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, key1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil/keeper") s1

/-- [frazil::view::shift]: loop body 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil.view.shift_loop.body
  (s : mldsa.keccak.Stream) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.U32))
    (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len out
  let i1 ← Array.index_usize profile.PLACES 0#usize
  if i < i1
  then
    let (b, s1) ← mldsa.keccak.Stream.byte s
    let i2 ← lift (b &&& 15#u8)
    let out1 ←
      if i2 < 9#u8
      then
        do
        let i3 ← lift (UScalar.cast .U32 b)
        let i4 ← lift (i3 &&& 15#u32)
        let i5 ← mldsa.ring.sub 4#u32 i4
        alloc.vec.Vec.push out i5
      else ok out
    let i3 ← b >>> 4#i32
    if i3 < 9#u8
    then
      let i4 ← lift (UScalar.cast .U32 b)
      let i5 ← i4 >>> 4#i32
      let i6 ← mldsa.ring.sub 4#u32 i5
      let out2 ← alloc.vec.Vec.push out1 i6
      ok (cont (s1, out2))
    else ok (cont (s1, out1))
  else ok (done out)

/-- [frazil::view::shift]: loop 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop]
def _root_.frazil.view.shift_loop
  (s : mldsa.keccak.Stream) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (s1, out1) => view.shift_loop.body s1 out1)
    (s, out)

/-- [frazil::view::shift]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.shift
  (coin : Slice Std.U8) (first : Array Std.U8 64#usize) (position : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice first)
  let i ← lift (UScalar.cast .U8 position)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ coin, s, s1 ]))
  let s3 ← seed_engine.hash.oracle (Rust.toStr "frazil/shift") s2
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U32 i2
  let out1 ← view.shift_loop s3 out
  let i3 ← Array.index_usize profile.PLACES 0#usize
  alloc.vec.Vec.truncate Global out1 i3

/-- [frazil::view::MARGIN]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.MARGIN : Std.I32 := 122#i32

/-- [frazil::view::picked]: loop body 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil.view.picked_loop0.body
  (w : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (moved : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done moved)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) moved
        i
    let i2 ← Slice.index_usize w i
    let i3 ← i1 + i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        moved i
    let i4 ← lift (i3 &&& 16383#u16)
    let moved1 := index_mut_back i4
    ok (cont (iter1, moved1))

/-- [frazil::view::picked]: loop 0:
    Source: 'frazil/src/view.rs' -/
@[rust_loop]
def _root_.frazil.view.picked_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U16)
  (moved : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, moved1) => view.picked_loop0.body w iter1 moved1)
    (iter, moved)

/-- [frazil::view::picked]: loop body 1:
    Source: 'frazil/src/view.rs' -/
@[rust_loop_body]
def _root_.frazil.view.picked_loop1.body
  (offset : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (shift : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shift)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) shift
        i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        offset i
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← mldsa.ring.from_signed i3
    let i5 ← mldsa.ring.add i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        shift i
    let shift1 := index_mut_back i5
    ok (cont (iter1, shift1))

/-- [frazil::view::picked]: loop 1:
    Source: 'frazil/src/view.rs' -/
@[rust_loop]
def _root_.frazil.view.picked_loop1
  (iter : core.ops.range.Range Std.Usize) (shift : alloc.vec.Vec Std.U32)
  (offset : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, shift1) => view.picked_loop1.body offset iter1 shift1)
    (iter, shift)

/-- [frazil::view::picked]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.picked
  (p : (key.Group × moulin_core.pick.OffsetTable))
  (t : ((Array Std.U8 64#usize) × (Slice Std.U8) × (Array Std.U8 64#usize)))
  (position : Std.Usize) (w : Slice Std.U16) :
  Result (Option view.Picked)
  := do
  let (group, table) := p
  let (mu, coin, first) := t
  let shift ← view.shift coin first position
  let s := alloc.vec.Vec.deref shift
  let v ← view.times group s
  let s1 := alloc.vec.Vec.deref v
  let moved ← view.phases s1
  let i := alloc.vec.Vec.len moved
  let moved1 ← view.picked_loop0 { start := 0#usize, «end» := i } w moved
  let s2 := alloc.vec.Vec.deref moved1
  let o ← moulin_core.pick.pick table view.MARGIN mu s2
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let offset ← moulin_core.pick.Pick.impl.offset val
    let i1 := alloc.vec.Vec.len shift
    let shift1 ←
      view.picked_loop1 { start := 0#usize, «end» := i1 } shift offset
    ok (some { shift := shift1, pick := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      view.Picked residual

/-- [frazil::view::challenge]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.challenge
  (pick : moulin_core.pick.Pick) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice pick.ctilde)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i ← lift (UScalar.cast .U32 pick.offset)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [frazil::view::COMMITMENT]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.COMMITMENT : Std.Usize := 2688#usize

/-- [frazil::view::LIST]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.LIST : Std.U8 := 0#u8

/-- [frazil::view::STEP]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.STEP : Std.U8 := 1#u8

/-- [frazil::view::SHOW]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.SHOW : Std.U8 := 2#u8

/-- [frazil::view::CLOSE]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.CLOSE : Std.U8 := 3#u8

/-- [frazil::view::SPEND]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.SPEND : Std.U8 := 4#u8

/-- [frazil::view::INDEX_LIST]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.INDEX_LIST : Std.U8 := 5#u8

/-- [frazil::view::RESPOND]
    Source: 'frazil/src/view.rs' -/
@[global_simps, irreducible] def _root_.frazil.view.RESPOND : Std.U8 := 6#u8

/-- [frazil::view::{impl core::clone::Clone for frazil::view::Name}::clone]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.Name.Insts.CoreCloneClone.clone
  (self : view.Name) : Result view.Name := do
  ok self

/-- Trait implementation: [frazil::view::{impl core::clone::Clone for frazil::view::Name}]
    Source: 'frazil/src/view.rs' -/
@[reducible]
def _root_.frazil.view.Name.Insts.CoreCloneClone : core.clone.Clone view.Name := {
  clone := view.Name.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::view::{impl core::marker::Copy for frazil::view::Name}]
    Source: 'frazil/src/view.rs' -/
@[reducible]
def _root_.frazil.view.Name.Insts.CoreMarkerCopy : core.marker.Copy view.Name := {
  cloneInst := view.Name.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::view::{impl core::marker::StructuralPartialEq for frazil::view::Name}]
    Source: 'frazil/src/view.rs' -/
@[reducible]
def _root_.frazil.view.Name.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq view.Name := {
}

/-- Trait implementation: [frazil::view::{impl core::cmp::PartialEq<frazil::view::Name> for frazil::view::Name}]
    Source: 'frazil/src/view.rs' -/
@[reducible]
impl_def view.Name.Insts.CoreCmpPartialEqName : core.cmp.PartialEq view.Name
  view.Name := {
  eq := view.Name.Insts.CoreCmpPartialEqName.eq
  ne := core.cmp.PartialEq.ne.trait_default
    view.Name.Insts.CoreCmpPartialEqName
}

/-- [frazil::view::{impl core::cmp::Eq for frazil::view::Name}::assert_fields_are_eq]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.Name.Insts.CoreCmpEq.assert_fields_are_eq
  (self : view.Name) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::view::{impl core::cmp::Eq for frazil::view::Name}]
    Source: 'frazil/src/view.rs' -/
@[reducible]
def _root_.frazil.view.Name.Insts.CoreCmpEq : core.cmp.Eq view.Name := {
  partialEqInst := view.Name.Insts.CoreCmpPartialEqName
  assert_fields_are_eq := view.Name.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::view::key_bytes]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.key_bytes (p : profile.Profile) : Result Std.Usize := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  if b
  then ok 32#usize
  else ok 64#usize

/-- [frazil::view::head_bytes]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.head_bytes
  (p : profile.Profile) (zeros : Std.Usize) : Result Std.Usize := do
  let i ← view.body_bytes p
  let i1 ← profile.Profile.bundles p
  let i2 ← seed_engine.wire.bytes i1 23#usize
  let i3 ← i - i2
  i3 + zeros

/-- [frazil::view::attempt]:
    Source: 'frazil/src/view.rs' -/
def _root_.frazil.view.attempt
  («name» : view.Name) (commitment : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice «name».batch)
  let i ← lift (UScalar.cast .U16 «name».index)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, commitment ]))
  seed_engine.hash.digest (Rust.toStr "frazil/attempt") s2

end frazil
