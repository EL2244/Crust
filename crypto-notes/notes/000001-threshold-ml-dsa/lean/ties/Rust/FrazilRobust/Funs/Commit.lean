-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys_of]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.At.keys_of_loop.body
  (i : Std.Usize) (j : Std.Usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want)) (alloc.vec.Vec frazil.sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let (a, b) ←
      if j < i2
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            others i1
        ok (j, i3)
      else
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            others i1
        ok (i3, j)
    let i3 ← items.term_key i a b
    let i4 ← 1#u32 <<< a
    let i5 ← 1#u32 <<< b
    let i6 ← lift (i4 ||| i5)
    let out1 ←
      alloc.vec.Vec.push out ({ block := i3, slot := 0#usize, owner := i6 } :
        frazil.sources.Want)
    ok (cont (iter1, out1))

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys_of]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.At.keys_of_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (j : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec frazil.sources.Want)
  :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  loop
    (fun (iter1, out1) => commit.At.keys_of_loop.body i j others iter1 out1)
    (iter, out)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys_of]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.keys_of
  (self : commit.At) (j : Std.Usize) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  let i ← Array.index_usize self.panels 1#usize
  let i1 ← 1#u32 <<< j
  let i2 ← lift (~~~ i1)
  let i3 ← lift (i &&& i2)
  let others ← seed_engine.program.members i3
  let i4 ← items.noise_key self.index j
  let i5 ← 1#u32 <<< j
  let out ←
    alloc.vec.Vec.push (alloc.vec.Vec.new frazil.sources.Want)
      ({ block := i4, slot := 0#usize, owner := i5 } : frazil.sources.Want)
  let i6 := alloc.vec.Vec.len others
  commit.At.keys_of_loop { start := 0#usize, «end» := i6 } self.index j others
    out

/-- [frazil_robust::commit::{frazil_robust::commit::At}::sends]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.sends
  (self : commit.At) (part : Std.Usize) (j : Std.Usize) : Result Bool := do
  let i ← Array.index_usize self.panels part
  let i1 ← i >>> j
  let i2 ← lift (i1 &&& 1#u32)
  ok (i2 = 1#u32)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::new]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.new
  (p : frazil.profile.Profile) (source : items.Source) (index : Std.Usize) :
  Result commit.At
  := do
  let i ← items.Source.panel source p 0#usize index
  let i1 ← items.Source.panel source p 1#usize index
  let i2 ← items.Source.slot source index
  ok
    {
      rid := source.rid,
      index,
      slot := i2,
      panels := (Array.make 2#usize [ i, i1 ])
    }

/-- [frazil_robust::commit::{frazil_robust::commit::At}::leaf]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.leaf
  (self : commit.At) (j : Std.Usize) (salt : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U16 self.index)
  let index ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice self.rid)
  let s1 ← lift (Array.to_slice index)
  let i1 ← lift (UScalar.cast .U8 j)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s3 ←
    lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, salt, message ]))
  seed_engine.hash.digest (Rust.toStr "frazil-robust/leaf") s3

/-- [frazil_robust::commit::{frazil_robust::commit::At}::places]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.places
  (self : commit.At) (part : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← Array.index_usize frazil.profile.PLACES part
  let b ← commit.At.sends self part j
  let i1 ← lift (UScalar.cast_fromBool .Usize b)
  i * i1

/-- [frazil_robust::commit::cover]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.cover_loop.body
  (add : Bool) (pad : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      if add
      then
        do
        let i2 ← Slice.index_usize x i
        let i3 ← Slice.index_usize pad i
        mldsa.ring.add i2 i3
      else
        do
        let i2 ← Slice.index_usize x i
        let i3 ← Slice.index_usize pad i
        mldsa.ring.sub i2 i3
    let s ← Slice.update x i i1
    ok (cont (iter1, s))

/-- [frazil_robust::commit::cover]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.cover_loop
  (iter : core.ops.range.Range Std.Usize) (add : Bool) (pad : Slice Std.U32)
  (x : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => commit.cover_loop.body add pad iter1 x1)
    (iter, x)

/-- [frazil_robust::commit::cover]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.cover
  (s : mldsa.keccak.Stream) (add : Bool) (pad : Slice Std.U32)
  (x : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32) × (Slice Std.U32))
  := do
  let (s1, pad1) ← seed_engine.hash.residues s pad
  let i := Slice.len x
  let x1 ← commit.cover_loop { start := 0#usize, «end» := i } add pad1 x
  ok (s1, pad1, x1)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::cover_both]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.cover_both
  (self : commit.At) (p : (Std.Usize × Std.Usize)) (key : Slice Std.U8)
  (pad : Slice Std.U32) (p1 : ((Slice Std.U32) × (Slice Std.U32))) :
  Result ((Slice Std.U32) × (Slice Std.U32) × (Slice Std.U32))
  := do
  let (wide, narrow) := p1
  let (j, l) := p
  let i ← lift (UScalar.cast .U16 self.index)
  let index ← lift (core.num.U16.to_le_bytes i)
  let a := Array.repeat 32#usize 0#u8
  let own ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let ends ←
    if j < l
    then
      do
      let i1 ← lift (UScalar.cast .U8 j)
      let i2 ← lift (UScalar.cast .U8 l)
      ok (Array.make 2#usize [ i1, i2 ] : Array Std.U8 2#usize)
    else
      do
      let i1 ← lift (UScalar.cast .U8 l)
      let i2 ← lift (UScalar.cast .U8 j)
      ok (Array.make 2#usize [ i1, i2 ] : Array Std.U8 2#usize)
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) own
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s key
  let a2 := to_slice_mut_back s1
  let own1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) own1
  let s2 ← lift (Array.to_slice self.rid)
  let s3 ← lift (Array.to_slice index)
  let s4 ← lift (Array.to_slice ends)
  let s5 ← lift (Array.to_slice (Array.make 3#usize [ s2, s3, s4 ]))
  let stream ← seed_engine.hash.prf a3 (Rust.toStr "frazil-robust/commit") s5
  let i1 ← commit.At.places self 0#usize j
  let b ← commit.At.sends self 0#usize l
  let i2 ← lift (UScalar.cast_fromBool .Usize b)
  let first ← i1 * i2
  let (s6, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) pad
      { «end» := first }
  let (s7, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) wide
      { «end» := first }
  let (stream1, s8, s9) ← commit.cover stream (j < l) s6 s7
  let i3 ← commit.At.places self 1#usize j
  let b1 ← commit.At.sends self 1#usize l
  let i4 ← lift (UScalar.cast_fromBool .Usize b1)
  let second ← i3 * i4
  let pad1 := index_mut_back s8
  let (s10, index_mut_back2) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) pad1
      { «end» := second }
  let (s11, index_mut_back3) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) narrow
      { «end» := second }
  let (_, s12, s13) ← commit.cover stream1 (j < l) s10 s11
  let pad2 := index_mut_back2 s12
  let wide1 := index_mut_back1 s9
  let narrow1 := index_mut_back3 s13
  ok (pad2, wide1, narrow1)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::cover_all]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.At.cover_all_loop.body
  (a : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize)
  (a1 : Array Std.U32 2#usize) (j : Std.Usize) (keys : Slice Std.U8)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wide : Slice Std.U32) (narrow : Slice Std.U32)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Slice Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ((Slice
    Std.U32) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wide, narrow))
  | some o1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let i3 ← o1 + 1#usize
    let i4 ← 32#usize * i3
    let i5 ← o1 + 2#usize
    let i6 ← 32#usize * i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) keys { start := i4, «end» := i6 }
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) pad
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (s2, wide1, narrow1) ←
      commit.At.cover_both { rid := a, index := i, slot := i1, panels := a1 }
        (j, i2) s s1 (wide, narrow)
    let v1 := deref_mut_back1 s2
    let pad1 := deref_mut_back v1
    ok (cont (iter1, wide1, narrow1, pad1))

/-- [frazil_robust::commit::{frazil_robust::commit::At}::cover_all]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.At.cover_all_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (i1 : Std.Usize) (a1 : Array Std.U32 2#usize) (j : Std.Usize)
  (keys : Slice Std.U8) (wide : Slice Std.U32) (narrow : Slice Std.U32)
  (others : alloc.vec.Vec Std.Usize)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((Slice Std.U32) × (Slice Std.U32))
  := do
  loop
    (fun (iter1, wide1, narrow1, pad1) => commit.At.cover_all_loop.body a i i1
      a1 j keys others iter1 wide1 narrow1 pad1)
    (iter, wide, narrow, pad)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::cover_all]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.cover_all
  (self : commit.At) (j : Std.Usize) (keys : Slice Std.U8)
  (wide : Slice Std.U32) (narrow : Slice Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32))
  := do
  let i ← Array.index_usize self.panels 1#usize
  let i1 ← 1#u32 <<< j
  let i2 ← lift (~~~ i1)
  let i3 ← lift (i &&& i2)
  let others ← seed_engine.program.members i3
  let i4 ← Array.index_usize frazil.profile.PLACES 1#usize
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i5 := alloc.vec.Vec.len others
  commit.At.cover_all_loop { start := 0#usize, «end» := i5 } self.rid
    self.index self.slot self.panels j keys wide narrow others pad

/-- [frazil_robust::commit::rounded]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.rounded
  (a : Std.U64) (e : Std.I64) (n : Std.Usize) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i1 ← lift (core.num.U64.wrapping_mul a i)
  let centre ← lift (UScalar.hcast .I64 i1)
  let i2 ← lift (core.num.I64.wrapping_add centre e)
  let i3 ← n - 1#usize
  let i4 ← 1#i64 <<< i3
  let i5 ← lift (core.num.I64.wrapping_add i2 i4)
  let i6 ← i5 >>> n
  mldsa.ring.reduce_signed i6

/-- [frazil_robust::commit::put_terms]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.put_terms_loop.body
  (n : Std.Usize) (weight : Std.U32) (centres : Slice Std.U64)
  (drawn : Slice Std.I64) (wire : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize centres i
    let i2 ← Slice.index_usize drawn i
    let i3 ← commit.rounded i1 i2 n
    let i4 ← Slice.index_usize wire i
    let i5 ← mldsa.ring.mul weight i4
    let i6 ← mldsa.ring.add i3 i5
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [frazil_robust::commit::put_terms]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.put_terms_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (weight : Std.U32)
  (out : alloc.vec.Vec Std.U32) (centres : Slice Std.U64)
  (drawn : Slice Std.I64) (wire : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => commit.put_terms_loop.body n weight centres drawn
      wire iter1 out1)
    (iter, out)

/-- [frazil_robust::commit::put_terms]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.put_terms
  (t : ((Slice Std.U64) × (Slice Std.I64) × (Slice Std.U32)))
  (t1 : (Std.Usize × Std.Usize × Std.U32)) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (centres, drawn, wire) := t
  let (count, n, weight) := t1
  commit.put_terms_loop { start := 0#usize, «end» := count } n weight out
    centres drawn wire

/-- [frazil_robust::commit::draw]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.draw
  (p : frazil.profile.Profile) (part : Std.Usize) (count : Std.Usize)
  (seed : Array Std.U8 64#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← lift (UScalar.cast .U64 part)
  let first ← 4#u64 * i
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← moulin_core.hash.seeded s s1 first
  let s3 ← lift (Array.to_slice seed)
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i1 ← first + 1#u64
  let s5 ← moulin_core.hash.seeded s3 s4 i1
  let s6 ← lift (Array.to_slice seed)
  let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i2 ← first + 2#u64
  let s8 ← moulin_core.hash.seeded s6 s7 i2
  let s9 ← lift (Array.to_slice seed)
  let s10 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let i3 ← first + 3#u64
  let s11 ← moulin_core.hash.seeded s9 s10 i3
  let i4 ← Array.index_usize p.panels part
  let i5 ← i4 - p.f
  let g ← frazil.commit.noise p part i5
  moulin_core.gauss.sample (Array.make 4#usize [ s2, s5, s8, s11 ]) g count

/-- [frazil_robust::commit::{frazil_robust::commit::At}::terms]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.terms
  (self : commit.At) (p : frazil.profile.Profile)
  (p1 : (Std.Usize × Std.Usize)) (p2 : ((Slice Std.U64) × (Slice Std.U32)))
  (seed : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let (centres, wire) := p2
  let (part, j) := p1
  let count ← commit.At.places self part j
  let drawn ← commit.draw p part count seed
  let v := alloc.vec.Vec.with_capacity Std.U32 count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let «by» ←
    if count > 0#usize
    then
      do
      let i ← Array.index_usize self.panels part
      seed_engine.fq.lagrange i j
    else ok 1#u32
  let weight ← if part = 0#usize
               then mldsa.ring.Q - «by»
               else ok «by»
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) drawn
  let s := alloc.vec.Vec.deref v1
  let i ← frazil.profile.Profile.ring p part
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out
  let v3 ← commit.put_terms (centres, s, wire) (count, i, weight) v2
  ok (deref_mut_back v3)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::bytes]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.bytes
  (self : commit.At) (p : frazil.profile.Profile) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← commit.At.places self 0#usize j
  let i1 ← seed_engine.wire.bytes i 23#usize
  let i2 ← Array.index_usize frazil.profile.PLACES 1#usize
  let i3 ← seed_engine.wire.bytes i2 p.digits
  i1 + i3

/-- [frazil_robust::commit::tops]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.tops_loop.body
  (digits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< digits
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← frazil.commit.OVER
    let i6 ← lift (core.num.U128.wrapping_mul i4 i5)
    let i7 ← i6 >>> 64#i32
    let i8 ← lift (UScalar.cast .U32 i7)
    let s ← Slice.update x i i8
    ok (cont (iter1, s))

/-- [frazil_robust::commit::tops]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.tops_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (digits : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => commit.tops_loop.body digits iter1 x1)
    (iter, x)

/-- [frazil_robust::commit::tops]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.tops
  (x : Slice Std.U32) (digits : Std.Usize) : Result (Slice Std.U32) := do
  let i := Slice.len x
  commit.tops_loop { start := 0#usize, «end» := i } x digits

/-- [frazil_robust::commit::image]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.image
  (group : frazil.key.Group) (mu : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      5#usize
  let mask ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 6#usize
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) mask
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 mu
  let m ← frazil.key.Group.matrix group
  let s3 := as_flattened_mut_back s2
  let v3 := deref_mut_back1 s3
  let mask1 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) mask1
  let s4 := alloc.vec.Vec.deref v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) out
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let s6 ← mldsa.ring.Matrix.times m s4 s5
  let v6 := deref_mut_back3 s6
  ok (deref_mut_back2 v6)

/-- [frazil_robust::commit::encoded]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.encoded_loop.body
  (keys : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize keys i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v1 ← seed_engine.k.K.encode k v
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [frazil_robust::commit::encoded]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.encoded_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.k.K)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => commit.encoded_loop.body keys iter1 out1)
    (iter, out)

/-- [frazil_robust::commit::encoded]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.encoded
  (keys : Slice seed_engine.k.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len keys
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len keys
  commit.encoded_loop { start := 0#usize, «end» := i2 } keys out

/-- [frazil_robust::commit::{frazil_robust::commit::At}::form]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.form
  (self : commit.At) (group : frazil.key.Group) (j : Std.Usize)
  (t : ((Slice Std.U64) × (Slice Std.U64) × (Slice Std.U32)))
  (keys : Slice seed_engine.k.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let (first, second, mask) := t
  let i ← lift (UScalar.cast .U16 self.index)
  let index ← lift (core.num.U16.to_le_bytes i)
  let key ← commit.encoded keys
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := 32#usize }
  let s1 ← lift (Array.to_slice self.rid)
  let s2 ← lift (Array.to_slice index)
  let i1 ← lift (UScalar.cast .U8 j)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-robust/seed") s4
  let seed ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let product ← commit.image group mask
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let wide ← commit.At.terms self group.profile (0#usize, j) (first, mask) a1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) product
  let s5 := alloc.vec.Vec.deref v1
  let s6 ← core.slice.SliceArray.as_flattened s5
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let narrow ← commit.At.terms self group.profile (1#usize, j) (second, s6) a2
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key
  let s7 := alloc.vec.Vec.deref v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) wide
  let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (v4, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow
  let (s9, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
  let (s10, s11) ← commit.At.cover_all self j s7 s8 s9
  let v5 := deref_mut_back3 s11
  let narrow1 := deref_mut_back2 v5
  let (v6, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow1
  let (s12, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v6)
  let s13 ← commit.tops s12 group.profile.digits
  let i2 ← commit.At.bytes self group.profile j
  let i3 ← i2 + 8#usize
  let v7 := alloc.vec.Vec.with_capacity Std.U8 i3
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v7
  let (v8, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v9 := deref_mut_back1 s10
  let wide1 := deref_mut_back v9
  let v10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) wide1
  let s14 := alloc.vec.Vec.deref v10
  let v11 ← seed_engine.wire.put_values v8 s14 23#usize
  let out1 := deref_mut_back6 v11
  let (v12, deref_mut_back7) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v13 := deref_mut_back5 s13
  let narrow2 := deref_mut_back4 v13
  let v14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) narrow2
  let s15 := alloc.vec.Vec.deref v14
  let v15 ← seed_engine.wire.put_values v12 s15 group.profile.digits
  ok (deref_mut_back7 v15)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::centres]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.At.centres_loop.body
  (p : frazil.profile.Profile) (part : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ← frazil.profile.Profile.scale p part
    let i3 ← lift (core.num.U64.wrapping_mul i1 i2)
    let i4 ← frazil.profile.Profile.ring p 0#usize
    let i5 ← seed_engine.gr.mask i4
    let i6 ← lift (i3 &&& i5)
    let i7 ← i6 >>> part
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i
    let v2 := index_mut_back i7
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [frazil_robust::commit::{frazil_robust::commit::At}::centres]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.At.centres_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (part : Std.Usize) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => commit.At.centres_loop.body p part iter1 out1)
    (iter, out)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::centres]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.centres
  (self : commit.At) (p : frazil.profile.Profile) (part : Std.Usize)
  (j : Std.Usize) (y : Slice Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let e ← frazil.profile.Profile.small p
  let i ← Array.index_usize self.panels part
  let i1 ← frazil.profile.Profile.slot p self.slot
  let a ← seed_engine.gr.lagrange e i j i1
  let v ← seed_engine.gr.first e y a
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) out
  let i2 := alloc.vec.Vec.len v1
  commit.At.centres_loop { start := 0#usize, «end» := i2 } p part out

/-- [frazil_robust::commit::planes]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.planes_loop.body
  (x : Slice Std.U64) (part : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) y
    let i ← frazil.profile.BOTH * c
    let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
    let i2 ← i1 * part
    let i3 ← i + i2
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i3 }
    let i4 ← Array.index_usize frazil.profile.PLACES part
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := i4 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v s1
    let y1 := deref_mut_back v1
    ok (cont (iter1, y1))

/-- [frazil_robust::commit::planes]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.planes_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (part : Std.Usize) (y : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, y1) => commit.planes_loop.body x part iter1 y1)
    (iter, y)

/-- [frazil_robust::commit::planes]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.planes
  (x : Slice Std.U64) (part : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let i ← Array.index_usize frazil.profile.PLACES 1#usize
  let i1 ← 8#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U64 i1
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len x
  let i3 ← i2 / frazil.profile.BOTH
  commit.planes_loop { start := 0#usize, «end» := i3 } x part y

/-- [frazil_robust::commit::{frazil_robust::commit::At}::part]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.part
  (self : commit.At) (p : frazil.profile.Profile) (part : Std.Usize)
  (j : Std.Usize) (x : Slice Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let y ← commit.planes x part
  let b ← commit.At.sends self part j
  if b
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) y
    let s := alloc.vec.Vec.deref v
    commit.At.centres self p part j s
  else
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U64)

/-- [frazil_robust::commit::root]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.root
  (rid : Array Std.U8 64#usize) (j : Std.Usize)
  (leaves : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice rid)
  let i ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← core.slice.SliceArray.as_flattened leaves
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-robust/root") s3

/-- [frazil_robust::commit::{frazil_robust::commit::At}::pairs]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.At.pairs_loop.body
  (self : commit.At) (all : Slice Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want)) (alloc.vec.Vec frazil.sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i1 ← Slice.index_usize all i
    let i2 ← Slice.index_usize all k
    let block ← items.term_key self.index i1 i2
    let i3 ← Slice.index_usize all i
    let i4 ← 1#u32 <<< i3
    let i5 ← Slice.index_usize all k
    let i6 ← 1#u32 <<< i5
    let owner ← lift (i4 ||| i6)
    let out1 ←
      alloc.vec.Vec.push out ({ block, slot := 0#usize, owner } :
        frazil.sources.Want)
    ok (cont (iter1, out1))

/-- [frazil_robust::commit::{frazil_robust::commit::At}::pairs]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.At.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (self : commit.At)
  (all : Slice Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  loop
    (fun (iter1, out1) => commit.At.pairs_loop.body self all i iter1 out1)
    (iter, out)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::pairs]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.pairs
  (self : commit.At) (all : Slice Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  let i1 ← i + 1#usize
  let i2 := Slice.len all
  commit.At.pairs_loop { start := i1, «end» := i2 } self all i out

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.At.keys_loop0.body
  (i : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want)) (alloc.vec.Vec frazil.sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i1
    let i3 ← items.noise_key i i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i1
    let i5 ← 1#u32 <<< i4
    let out1 ←
      alloc.vec.Vec.push out ({ block := i3, slot := 0#usize, owner := i5 } :
        frazil.sources.Want)
    ok (cont (iter1, out1))

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.At.keys_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec frazil.sources.Want) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  loop
    (fun (iter1, out1) => commit.At.keys_loop0.body i all iter1 out1)
    (iter, out)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys]: loop body 1:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.At.keys_loop1.body
  (a : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize)
  (a1 : Array Std.U32 2#usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want)) (alloc.vec.Vec frazil.sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let s := alloc.vec.Vec.deref all
    let out1 ←
      commit.At.pairs { rid := a, index := i, slot := i1, panels := a1 } s i2
        out
    ok (cont (iter1, out1))

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys]: loop 1:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.At.keys_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (i1 : Std.Usize) (a1 : Array Std.U32 2#usize)
  (all : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec frazil.sources.Want) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  loop
    (fun (iter1, out1) => commit.At.keys_loop1.body a i i1 a1 all iter1 out1)
    (iter, out)

/-- [frazil_robust::commit::{frazil_robust::commit::At}::keys]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.keys
  (self : commit.At) : Result (alloc.vec.Vec frazil.sources.Want) := do
  let i ← Array.index_usize self.panels 1#usize
  let all ← seed_engine.program.members i
  let i1 := alloc.vec.Vec.len all
  let out ←
    commit.At.keys_loop0 { start := 0#usize, «end» := i1 } self.index all
      (alloc.vec.Vec.new frazil.sources.Want)
  let i2 := alloc.vec.Vec.len all
  commit.At.keys_loop1 { start := 0#usize, «end» := i2 } self.rid self.index
    self.slot self.panels all out

/-- [frazil_robust::commit::{impl core::clone::Clone for frazil_robust::commit::At}::clone]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.Insts.CoreCloneClone.clone
  (self : commit.At) : Result commit.At := do
  ok self

/-- Trait implementation: [frazil_robust::commit::{impl core::clone::Clone for frazil_robust::commit::At}]
    Source: 'frazil-robust/src/commit.rs' -/
@[reducible]
def _root_.frazil_robust.commit.At.Insts.CoreCloneClone : core.clone.Clone commit.At := {
  clone := commit.At.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::commit::{impl core::marker::Copy for frazil_robust::commit::At}]
    Source: 'frazil-robust/src/commit.rs' -/
@[reducible]
def _root_.frazil_robust.commit.At.Insts.CoreMarkerCopy : core.marker.Copy commit.At := {
  cloneInst := commit.At.Insts.CoreCloneClone
}

/-- [frazil_robust::commit::{frazil_robust::commit::At}::read]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.At.read
  (self : commit.At) (p : frazil.profile.Profile) (j : Std.Usize)
  (b : Slice Std.U8) :
  Result (core.result.Result (Array (alloc.vec.Vec Std.U32) 2#usize)
    seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← commit.At.bytes self p j
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i2 ← commit.At.places self 0#usize j
    let i3 ← seed_engine.wire.bytes i2 23#usize
    let (first, second) ← core.slice.Slice.split_at b i3
    let i4 ← commit.At.places self 0#usize j
    let r ← seed_engine.wire.take_residues first i4
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i5 ← Array.index_usize frazil.profile.PLACES 1#usize
      let r1 ← seed_engine.wire.take_values second i5 p.digits
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (Array.make 2#usize [ val, val1 ]))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (alloc.vec.Vec Std.U32) 2#usize) (core.convert.FromSame
          seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array (alloc.vec.Vec Std.U32) 2#usize) (core.convert.FromSame
        seed_engine.Abort) residual

/-- [frazil_robust::commit::add_terms]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.add_terms_loop0.body
  (terms : Array (alloc.vec.Vec Std.U32) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (e : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some i =>
    let i1 ← Slice.index_usize e i
    let v ← Array.index_usize terms 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i3 ← mldsa.ring.add i1 i2
    let s ← Slice.update e i i3
    ok (cont (iter1, s))

/-- [frazil_robust::commit::add_terms]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.add_terms_loop0
  (iter : core.ops.range.Range Std.Usize)
  (terms : Array (alloc.vec.Vec Std.U32) 2#usize) (e : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, e1) => commit.add_terms_loop0.body terms iter1 e1)
    (iter, e)

/-- [frazil_robust::commit::add_terms]: loop body 1:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.add_terms_loop1.body
  (terms : Array (alloc.vec.Vec Std.U32) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digits)
  | some i =>
    let v ← Array.index_usize terms 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← Slice.index_usize digits i
    let i3 ← i2 + i1
    let s ← Slice.update digits i i3
    ok (cont (iter1, s))

/-- [frazil_robust::commit::add_terms]: loop 1:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.add_terms_loop1
  (iter : core.ops.range.Range Std.Usize)
  (terms : Array (alloc.vec.Vec Std.U32) 2#usize) (digits : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, digits1) => commit.add_terms_loop1.body terms iter1 digits1)
    (iter, digits)

/-- [frazil_robust::commit::add_terms]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.add_terms
  (terms : Array (alloc.vec.Vec Std.U32) 2#usize) (e : Slice Std.U32)
  (digits : Slice Std.U32) :
  Result ((Slice Std.U32) × (Slice Std.U32))
  := do
  let v ← Array.index_usize terms 0#usize
  let i := alloc.vec.Vec.len v
  let e1 ← commit.add_terms_loop0 { start := 0#usize, «end» := i } terms e
  let i1 ← Array.index_usize frazil.profile.PLACES 1#usize
  let digits1 ←
    commit.add_terms_loop1 { start := 0#usize, «end» := i1 } terms digits
  ok (e1, digits1)

/-- [frazil_robust::commit::middle]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.middle_loop.body
  (p : frazil.profile.Profile) (digits : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ← Slice.index_usize digits i
    let i2 ← 1#u32 <<< p.digits
    let i3 ← i2 - 1#u32
    let i4 ← lift (i1 &&& i3)
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← 2#u64 * i5
    let i7 ← Array.index_usize p.panels 1#usize
    let i8 ← lift (UScalar.cast .U64 i7)
    let twice ← i6 + i8
    let i9 ← Slice.index_usize w i
    let i10 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i11 ← i10 * twice
    let i12 ← 1#u64 <<< p.digits
    let i13 ← i11 + i12
    let i14 ← p.digits + 1#usize
    let i15 ← i13 >>> i14
    let i16 ← mldsa.ring.reduce i15
    let i17 ← mldsa.ring.add i9 i16
    let s ← Slice.update w i i17
    ok (cont (iter1, s))

/-- [frazil_robust::commit::middle]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.middle_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (digits : Slice Std.U32) (w : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, w1) => commit.middle_loop.body p digits iter1 w1)
    (iter, w)

/-- [frazil_robust::commit::middle]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.middle
  (p : frazil.profile.Profile) (digits : Slice Std.U32) (w : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len w
  commit.middle_loop { start := 0#usize, «end» := i } p digits w

/-- [frazil_robust::commit::add]: loop body 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.commit.add_loop.body
  (terms : Slice (Array (alloc.vec.Vec Std.U32) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (e : alloc.vec.Vec Std.U32)
  (digits : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, digits))
  | some j =>
    let a ← Slice.index_usize terms j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut e)
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut digits)
    let (s2, s3) ← commit.add_terms a s s1
    let digits1 := deref_mut_back1 s3
    let e1 := deref_mut_back s2
    ok (cont (iter1, e1, digits1))

/-- [frazil_robust::commit::add]: loop 0:
    Source: 'frazil-robust/src/commit.rs' -/
@[rust_loop]
def _root_.frazil_robust.commit.add_loop
  (iter : core.ops.range.Range Std.Usize)
  (terms : Slice (Array (alloc.vec.Vec Std.U32) 2#usize))
  (e : alloc.vec.Vec Std.U32) (digits : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, e1, digits1) => commit.add_loop.body terms iter1 e1 digits1)
    (iter, e, digits)

/-- [frazil_robust::commit::add]:
    Source: 'frazil-robust/src/commit.rs' -/
def _root_.frazil_robust.commit.add
  (group : frazil.key.Group)
  (terms : Slice (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U16))
  := do
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let e ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 ← Array.index_usize frazil.profile.PLACES 1#usize
  let digits ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 := Slice.len terms
  let (e1, digits1) ←
    commit.add_loop { start := 0#usize, «end» := i2 } terms e digits
  let s := alloc.vec.Vec.deref e1
  let w ← frazil.view.times group s
  let s1 := alloc.vec.Vec.deref digits1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
  let s3 ← commit.middle group.profile s1 s2
  let w1 := deref_mut_back s3
  let s4 := alloc.vec.Vec.deref w1
  let v ← frazil.view.phases s4
  ok (e1, v)

end frazil_robust
