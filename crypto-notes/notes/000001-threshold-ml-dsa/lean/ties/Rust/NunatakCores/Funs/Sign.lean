-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.Rule
import Rust.NunatakCores.Funs.Values
import Rust.NunatakCores.Funs.View
import Rust.NunatakCores.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::sign::layer]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.layer_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (l : seed_engine.keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : seed_engine.keys.Tag) (o : seed_engine.keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option seed_engine.sealed.Hedge)
  (group : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some l1 =>
    if l1 != i3
    then
      let s ← lift (Array.to_slice (Array.make 1#usize [ group ]))
      let (a3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) out l1
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
      let s2 ←
        seed_engine.keys.Keys.pair
          {
            terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
            me := i3,
            «name» := a1,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t,
            origin := o,
            salt := a2,
            «seal» := o1
          } l1 (Rust.toStr "nunatak-cores/layer") s s1
      let a4 := to_slice_mut_back s2
      let out1 := index_mut_back a4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_cores::sign::layer]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.layer_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : seed_engine.keys.Tag)
  (o : seed_engine.keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option seed_engine.sealed.Hedge) (group : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => sign.layer_loop.body i i1 a l i2 i3 a1 v v1 v2 v3 v4
      t o a2 o1 group iter1 out1)
    (iter, out)

/-- [nunatak_cores::sign::layer]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.layer
  (keys : seed_engine.keys.Keys) (group : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      keys.terms.n
  let i := alloc.vec.Vec.len out
  sign.layer_loop { start := 0#usize, «end» := i } keys.terms.n keys.terms.f
    keys.terms.holders keys.terms.long keys.terms.slots keys.me keys.name
    keys.pairs keys.sets keys.seeds keys.crews keys.covers keys.tag keys.origin
    keys.salt keys.seal group out

/-- [nunatak_cores::sign::approval]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.approval
  (key1 : Array Std.U8 32#usize)
  (names : Array (Array Std.U8 64#usize) 4#usize) («from» : Std.Usize)
  («to» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← lift (UScalar.cast .U8 «from»)
  let i1 ← lift (UScalar.cast .U8 «to»)
  let a ← Array.index_usize names 0#usize
  let s ← lift (Array.to_slice a)
  let a1 ← Array.index_usize names 1#usize
  let s1 ← lift (Array.to_slice a1)
  let a2 ← Array.index_usize names 2#usize
  let s2 ← lift (Array.to_slice a2)
  let a3 ← Array.index_usize names 3#usize
  let s3 ← lift (Array.to_slice a3)
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  seed_engine.hash.short key1 (Rust.toStr "nunatak-cores/approve") s5

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::pads]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.pads
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (l : Std.Usize) (label : Str)
  (number : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let tail ←
    if share.me < l
    then
      do
      let i ← lift (UScalar.cast .U8 number)
      let i1 ← lift (UScalar.cast .U8 share.me)
      let i2 ← lift (UScalar.cast .U8 l)
      ok (Array.make 3#usize [ i, i1, i2 ] : Array Std.U8 3#usize)
    else
      do
      let i ← lift (UScalar.cast .U8 number)
      let i1 ← lift (UScalar.cast .U8 l)
      let i2 ← lift (UScalar.cast .U8 share.me)
      ok (Array.make 3#usize [ i, i1, i2 ] : Array Std.U8 3#usize)
  let a ← Slice.index_usize layer l
  let s ← lift (Array.to_slice share.group.kid)
  let s1 ← lift (Array.to_slice self.d)
  let s2 ← lift (Array.to_slice tail)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.prf a label s3

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::stream]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.stream
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (l : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let i ← rule.PAD_STEP
  let b ← view.Limits.holds limits i
  if b
  then
    if self.number = 0#usize
    then
      sign.Step.pads self share layer l (Rust.toStr "nunatak-cores/top") self.number
    else
      if self.number <= share.group.profile.stages
      then
        sign.Step.pads self share layer l (Rust.toStr "nunatak-cores/block")
          self.number
      else
        let i1 ← share.group.profile.stages + 1#usize
        if self.number = i1
        then
          sign.Step.pads self share layer l (Rust.toStr "nunatak-cores/nonce")
            self.number
        else
          sign.Step.pads self share layer l (Rust.toStr "nunatak-cores/release")
            self.number
  else sign.Step.pads self share layer l (Rust.toStr "any") 0#usize

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::others]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.others
  (self : sign.Step) (me : Std.Usize) (limits : view.Limits) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← rule.PADS
  let b ← view.Limits.holds limits i
  let all ← if b
            then ok self.signers
            else ok 0#u32
  let i1 ← 1#u32 <<< me
  let i2 ← lift (~~~ i1)
  let i3 ← lift (all &&& i2)
  seed_engine.program.members i3

/-- [nunatak_cores::sign::shift_residues]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.shift_residues_loop0.body
  (pad : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values1 : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values1)
  | some l =>
    let i ← Slice.index_usize values1 l
    let i1 ← Slice.index_usize pad l
    let i2 ← mldsa.ring.add i i1
    let s ← Slice.update values1 l i2
    ok (cont (iter1, s))

/-- [nunatak_cores::sign::shift_residues]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.shift_residues_loop0
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (pad : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values2) => sign.shift_residues_loop0.body pad iter1 values2)
    (iter, values1)

/-- [nunatak_cores::sign::shift_residues]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.shift_residues_loop1.body
  (pad : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (values1 : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values1)
  | some l =>
    let i ← Slice.index_usize values1 l
    let i1 ← Slice.index_usize pad l
    let i2 ← mldsa.ring.sub i i1
    let s ← Slice.update values1 l i2
    ok (cont (iter1, s))

/-- [nunatak_cores::sign::shift_residues]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.shift_residues_loop1
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (pad : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values2) => sign.shift_residues_loop1.body pad iter1 values2)
    (iter, values1)

/-- [nunatak_cores::sign::shift_residues]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.shift_residues
  (values1 : Slice Std.U32) (pad : Slice Std.U32) (add : Bool) :
  Result (Slice Std.U32)
  := do
  if add
  then
    let i := Slice.len pad
    sign.shift_residues_loop0 { start := 0#usize, «end» := i } values1 pad
  else
    let i := Slice.len pad
    sign.shift_residues_loop1 { start := 0#usize, «end» := i } values1 pad

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::send_residues]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.send_residues_loop.body
  (self : sign.Step) (g : key.Group) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec seed_engine.fq.F) (v3 : alloc.vec.Vec seed_engine.k.K)
  (v4 : alloc.vec.Vec seed_engine.fq.F) (v5 : alloc.vec.Vec seed_engine.k.K)
  (v6 : alloc.vec.Vec seed_engine.fq.F) (a : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a1 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values1 : alloc.vec.Vec Std.U32) (pad : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (values1, pad))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let s ←
      sign.Step.stream self
        {
          group := g,
          me := i,
          s1 := v,
          s2 := v1,
          tag := v2,
          bit_tag := v3,
          tags := v4,
          bit_tags := v5,
          sigmas := v6,
          own := a,
          origin := o,
          setup := a1
        } layer limits i2
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let (_, s2) ← seed_engine.hash.residues s s1
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut values1)
    let pad1 := deref_mut_back s2
    let s4 := alloc.vec.Vec.deref pad1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let s5 ← sign.shift_residues s3 s4 (i < i3)
    let values2 := deref_mut_back1 s5
    ok (cont (iter1, values2, pad1))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::send_residues]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.send_residues_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step) (g : key.Group)
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec seed_engine.fq.F) (v3 : alloc.vec.Vec seed_engine.k.K)
  (v4 : alloc.vec.Vec seed_engine.fq.F) (v5 : alloc.vec.Vec seed_engine.k.K)
  (v6 : alloc.vec.Vec seed_engine.fq.F) (a : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a1 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (values1 : alloc.vec.Vec Std.U32) (others : alloc.vec.Vec Std.Usize)
  (pad : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values2, pad1) => sign.Step.send_residues_loop.body self g i v
      v1 v2 v3 v4 v5 v6 a o a1 layer limits others iter1 values2 pad1)
    (iter, values1, pad)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::send_residues]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.send_residues
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (values1 : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let others ← sign.Step.others self share.me limits
  let i := alloc.vec.Vec.len values1
  let pad ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := alloc.vec.Vec.len others
  let (values2, pad1) ←
    sign.Step.send_residues_loop { start := 0#usize, «end» := i1 } self
      share.group share.me share.s1 share.s2 share.tag share.bit_tag 
      share.tags share.bit_tags share.sigmas share.own share.origin share.setup
      layer limits values1 others pad
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) pad1
  let s := alloc.vec.Vec.deref values2
  ct.open_slice core.marker.CopyU32 s
  let s1 := alloc.vec.Vec.deref values2
  seed_engine.wire.put_values out s1 23#usize

/-- [nunatak_cores::sign::shift_words]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.shift_words_loop0_loop0.body
  (add : Bool) (p : Std.Usize) (part : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values1)
  | some j =>
    let x ←
      if add
      then Array.index_usize part j
      else do
           let i ← Array.index_usize part j
           core.num.U32.wrapping_neg i
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize values1 i1
    let i3 ← lift (core.num.U32.wrapping_add i2 x)
    let i4 ← 256#usize * p
    let i5 ← i4 + j
    let s ← Slice.update values1 i5 i3
    ok (cont (iter1, s))

/-- [nunatak_cores::sign::shift_words]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.shift_words_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (add : Bool) (p : Std.Usize) (part : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values2) => sign.shift_words_loop0_loop0.body add p part iter1
      values2)
    (iter, values1)

/-- [nunatak_cores::sign::shift_words]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.shift_words_loop0.body
  (bits : Std.Usize) (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (values1 : Slice Std.U32) (s : mldsa.keccak.Stream) (pad : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    mldsa.keccak.Stream × (Slice Std.U8)) ((Slice Std.U32) ×
    mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values1, s, pad))
  | some p =>
    let (s1, pad1) ← mldsa.keccak.Stream.squeeze s pad
    let i ← lift (UScalar.cast .U32 bits)
    let part ← mldsa.encode.unpack pad1 0#usize i
    let values2 ←
      sign.shift_words_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        values1 add p part
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) part
    ok (cont (iter1, values2, s1, pad1))

/-- [nunatak_cores::sign::shift_words]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.shift_words_loop0
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (s : mldsa.keccak.Stream) (pad : Slice Std.U8) (bits : Std.Usize)
  (add : Bool) :
  Result ((Slice Std.U32) × mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, values2, s1, pad1) => sign.shift_words_loop0.body bits add
      iter1 values2 s1 pad1)
    (iter, values1, s, pad)

/-- [nunatak_cores::sign::shift_words]:
    Source: 'nunatak-cores/src/sign.rs' -/
@[reducible]
def _root_.nunatak_cores.sign.shift_words
  (values1 : Slice Std.U32) (s : mldsa.keccak.Stream) (pad : Slice Std.U8)
  (bits : Std.Usize) (add : Bool) :
  Result ((Slice Std.U32) × mldsa.keccak.Stream × (Slice Std.U8))
  := do
  sign.shift_words_loop0 { start := 0#usize, «end» := 5#usize } values1 s pad
    bits add

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.release_loop0.body
  (attempt : items.Attempt) (u : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (values1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (items.Attempt × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempt, values1))
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        attempt.mask l
    let i1 ← lift (IScalar.hcast .U32 i)
    let i2 ← lift (core.num.U32.wrapping_mul i1 8#u32)
    let i3 ← Slice.index_usize u l
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← lift (core.num.U32.wrapping_add i2 i4)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values1 l
    let values2 := index_mut_back i5
    ok (cont (iter1, values2))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.release_loop0
  (iter : core.ops.range.Range Std.Usize) (attempt : items.Attempt)
  (u : Slice Std.U8) (values1 : alloc.vec.Vec Std.U32) :
  Result (items.Attempt × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values2) => sign.Step.release_loop0.body attempt u iter1
      values2)
    (iter, values1)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.release_loop1.body
  (attempt : items.Attempt) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values1)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values1 l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        attempt.joint l
    let i2 ← mldsa.ring.mul weight i1
    let i3 ← mldsa.ring.add i i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values1 l
    let values2 := index_mut_back i3
    ok (cont (iter1, values2))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.release_loop1
  (iter : core.ops.range.Range Std.Usize) (attempt : items.Attempt)
  (values1 : alloc.vec.Vec Std.U32) (weight : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values2) => sign.Step.release_loop1.body attempt weight iter1
      values2)
    (iter, values1)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop body 2:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.release_loop2.body
  (self : sign.Step) (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a3 : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a4 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a5 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (bits : Std.Usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values1 : alloc.vec.Vec Std.U32)
  (pad : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (values1, pad))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let s ←
      sign.Step.stream self
        {
          group :=
            {
              profile := p,
              holders := a,
              kid := a1,
              pk := v,
              tr := a2,
              a := m,
              t := a3
            },
          me := i,
          s1 := v1,
          s2 := v2,
          tag := v3,
          bit_tag := v4,
          tags := v5,
          bit_tags := v6,
          sigmas := v7,
          own := a4,
          origin := o,
          setup := a5
        } layer limits i2
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values1)
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut pad)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i1
    let (s3, _, s4) ← sign.shift_words s1 s s2 bits (i < i3)
    let pad1 := deref_mut_back1 s4
    let values2 := deref_mut_back s3
    ok (cont (iter1, values2, pad1))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop 2:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.release_loop2
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step)
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a3 : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a4 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a5 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (values1 : alloc.vec.Vec Std.U32) (bits : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (pad : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, values2, pad1) => sign.Step.release_loop2.body self p a a1 v
      a2 m a3 i v1 v2 v3 v4 v5 v6 v7 a4 o a5 layer limits bits others iter1
      values2 pad1)
    (iter, values1, pad)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop body 3:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.release_loop3.body
  (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values1)
  | some l =>
    let i ← 1#u32 <<< bits
    let i1 ← i - 1#u32
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values1 l
    let i3 ← lift (i2 &&& i1)
    let values2 := index_mut_back i3
    ok (cont (iter1, values2))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]: loop 3:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.release_loop3
  (iter : core.ops.range.Range Std.Usize) (values1 : alloc.vec.Vec Std.U32)
  (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values2) => sign.Step.release_loop3.body bits iter1 values2)
    (iter, values1)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::release]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.release
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (attempt : items.Attempt) (u : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let values1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.NONCE
  let (attempt1, values2) ←
    sign.Step.release_loop0 { start := 0#usize, «end» := profile.NONCE }
      attempt u values1
  let o ← profile.Profile.release_bits share.group.profile
  match o with
  | none =>
    let i ← seed_engine.fq.lagrange self.signers share.me
    let weight ← mldsa.ring.mul 8#u32 i
    let values3 ←
      sign.Step.release_loop1 { start := 0#usize, «end» := profile.NONCE }
        attempt1 values2 weight
    sign.Step.send_residues self share layer limits values3 out
  | some bits =>
    let others ← sign.Step.others self share.me limits
    let i ← 32#usize * bits
    let pad ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let i1 := alloc.vec.Vec.len others
    let (values3, pad1) ←
      sign.Step.release_loop2 { start := 0#usize, «end» := i1 } self
        share.group.profile share.group.holders share.group.kid share.group.pk
        share.group.tr share.group.a share.group.t share.me share.s1 
        share.s2 share.tag share.bit_tag share.tags share.bit_tags share.sigmas
        share.own share.origin share.setup layer limits values2 bits others pad
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) pad1
    let values4 ←
      sign.Step.release_loop3 { start := 0#usize, «end» := profile.NONCE }
        values3 bits
    let s := alloc.vec.Vec.deref values4
    ct.open_slice core.marker.CopyU32 s
    let s1 := alloc.vec.Vec.deref values4
    seed_engine.wire.put_values out s1 bits

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::terms]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.terms_loop.body
  (self : sign.Step) (g : key.Group) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec seed_engine.fq.F) (v3 : alloc.vec.Vec seed_engine.k.K)
  (v4 : alloc.vec.Vec seed_engine.fq.F) (v5 : alloc.vec.Vec seed_engine.k.K)
  (v6 : alloc.vec.Vec seed_engine.fq.F) (a : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a1 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (others : alloc.vec.Vec Std.Usize)
  («name» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : seed_engine.fq.F) (y : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.fq.F ×
    seed_engine.k.K) (seed_engine.fq.F × seed_engine.k.K))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (x, y))
  | some o2 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let s ←
      sign.Step.pads self
        {
          group := g,
          me := i,
          s1 := v,
          s2 := v1,
          tag := v2,
          bit_tag := v3,
          tags := v4,
          bit_tags := v5,
          sigmas := v6,
          own := a,
          origin := o,
          setup := a1
        } layer i1 (Rust.toStr "nunatak-cores/tag") «name»
    let (pad, s1) ← seed_engine.fq.F.draw s
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o2
    let x1 ←
      if i < i2
      then seed_engine.fq.F.plus x pad
      else seed_engine.fq.F.minus x pad
    let (k, _) ← seed_engine.k.K.draw s1
    let y1 ← seed_engine.k.K.plus y k
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes pad
    ok (cont (iter1, x1, y1))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::terms]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step) (g : key.Group)
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec seed_engine.fq.F) (v3 : alloc.vec.Vec seed_engine.k.K)
  (v4 : alloc.vec.Vec seed_engine.fq.F) (v5 : alloc.vec.Vec seed_engine.k.K)
  (v6 : alloc.vec.Vec seed_engine.fq.F) (a : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a1 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (others : alloc.vec.Vec Std.Usize)
  (x : seed_engine.fq.F) (y : seed_engine.k.K) («name» : Std.Usize) :
  Result (seed_engine.fq.F × seed_engine.k.K)
  := do
  loop
    (fun (iter1, x1, y1) => sign.Step.terms_loop.body self g i v v1 v2 v3 v4 v5
      v6 a o a1 layer others «name» iter1 x1 y1)
    (iter, x, y)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::terms]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.terms
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (c_hat : Array Std.U32 256#usize) (attempt : items.Attempt) (i : Std.Usize)
  (v : Std.Usize) (weights : (Std.U32 × seed_engine.k.K)) :
  Result (seed_engine.fq.F × seed_engine.k.K)
  := do
  let others ← sign.Step.others self share.me limits
  let sum ← seed_engine.fq.Sum.Insts.CoreDefaultDefault.default
  let i1 ← key.SLOTS * v
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.fq.F) share.sigmas { start := i1 }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.fq.F) s { «end» := key.SLOTS }
  let s2 ← lift (Array.to_slice c_hat)
  let sum1 ← seed_engine.fq.Sum.add_scaled sum s1 s2
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.fq.F) attempt.zeta i
  let f1 ← seed_engine.fq.Sum.reduce sum1
  let f2 ← seed_engine.fq.F.plus f f1
  let (i2, k) := weights
  let x ← seed_engine.fq.F.scale f2 i2
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      attempt.bit_zeta i
  let y ← seed_engine.k.K.times k1 k
  let i3 ← rule.TAG_TARGET
  let b ← view.Limits.holds limits i3
  let «name» ← if b
               then ok v
               else ok 0#usize
  let i4 := alloc.vec.Vec.len others
  let (x1, y1) ←
    sign.Step.terms_loop { start := 0#usize, «end» := i4 } self share.group
      share.me share.s1 share.s2 share.tag share.bit_tag share.tags
      share.bit_tags share.sigmas share.own share.origin share.setup layer
      others x y «name»
  let _ ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.fq.Sum.Insts.ZeroizeDefaultIsZeroes sum1
  ok (x1, y1)

/-- [nunatak_cores::sign::transform]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.transform
  (c : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  mldsa.ring.ntt c

/-- [nunatak_cores::sign::shifted]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.shifted_loop0_loop0.body
  (points : Slice Std.U32) (factor : Std.U32) (weight : Std.U32)
  (i : Std.Usize) (product : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← 256#usize * i
    let i2 ← i1 + j
    let i3 ← Slice.index_usize points i2
    let i4 ← Array.index_usize product j
    let i5 ← mldsa.ring.mul factor i4
    let x ← mldsa.ring.add i3 i5
    let i6 ← mldsa.ring.mul weight x
    let i7 ← 256#usize * i
    let i8 ← i7 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i8
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [nunatak_cores::sign::shifted]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.shifted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (factor : Std.U32) (weight : Std.U32) (out : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (product : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.shifted_loop0_loop0.body points factor weight i
      product iter1 out1)
    (iter, out)

/-- [nunatak_cores::sign::shifted]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.shifted_loop0.body
  (points : Slice Std.U32) (c_hat : Array Std.U32 256#usize)
  (key1 : Slice (Array Std.U32 256#usize)) (factor : Std.U32)
  (weight : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize key1 i
    let product ← mldsa.ring.multiply_out c_hat a
    let out1 ←
      sign.shifted_loop0_loop0 { start := 0#usize, «end» := 256#usize } points
        factor weight out i product
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) product
    ok (cont (iter1, out1))

/-- [nunatak_cores::sign::shifted]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.shifted_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (c_hat : Array Std.U32 256#usize) (key1 : Slice (Array Std.U32 256#usize))
  (factor : Std.U32) (weight : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => sign.shifted_loop0.body points c_hat key1 factor
      weight iter1 out1)
    (iter, out)

/-- [nunatak_cores::sign::shifted]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.shifted
  (points : Slice Std.U32) (c_hat : Array Std.U32 256#usize)
  (key1 : Slice (Array Std.U32 256#usize)) (factor : Std.U32)
  (weight : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len key1
  sign.shifted_loop0 { start := 0#usize, «end» := i1 } points c_hat key1 factor
    weight out

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::nonce]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.nonce_loop.body
  (share : key.Share) (i : Std.U32) (a : Array Std.U8 64#usize)
  (i1 : Std.Usize) (p : profile.Profile) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (me : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a5 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a6 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (c_hat : Array Std.U32 256#usize) (i2 : Std.U32) (k : seed_engine.k.K)
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (attempt : items.Attempt) (out : alloc.vec.Vec Std.U8) (f : seed_engine.fq.F)
  (k1 : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Attempt ×
    (alloc.vec.Vec Std.U8) × seed_engine.fq.F × seed_engine.k.K)
    ((alloc.vec.Vec Std.U8) × seed_engine.fq.F × seed_engine.k.K))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (out, f, k1))
  | some i3 =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i3
    let (x, y) ←
      sign.Step.terms { signers := i, d := a, number := i1 }
        {
          group :=
            {
              profile := p,
              holders := a1,
              kid := a2,
              pk := v,
              tr := a3,
              a := m,
              t := a4
            },
          me,
          s1 := v1,
          s2 := v2,
          tag := v3,
          bit_tag := v4,
          tags := v5,
          bit_tags := v6,
          sigmas := v7,
          own := a5,
          origin := o,
          setup := a6
        } layer limits c_hat attempt i3 i4 (i2, k)
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i3
    let (attempt1, out1, f1, k2) ←
      if i5 = share.me
      then
        do
        let (f2, k3) := attempt.shown
        let f3 ← seed_engine.fq.F.plus x f2
        let k4 ← seed_engine.k.K.plus y k3
        ok (attempt, out, f3, k4)
      else
        do
        let f2 ← ct.open seed_engine.fq.F.Insts.CoreMarkerCopy x
        let out2 ← seed_engine.wire.put_f out f2
        let k3 ← ct.open seed_engine.k.K.Insts.CoreMarkerCopy y
        let out3 ← seed_engine.k.K.encode k3 out2
        ok (attempt, out3, f, k1)
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes x
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes y
    ok (cont (iter1, attempt1, out1, f1, k2))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::nonce]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.nonce_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (a : Array Std.U8 64#usize) (i1 : Std.Usize) (p : profile.Profile)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (me : Std.Usize) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a5 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a6 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (attempt : items.Attempt) (out : alloc.vec.Vec Std.U8)
  (c_hat : Array Std.U32 256#usize) (i2 : Std.U32) (k : seed_engine.k.K)
  (signers : alloc.vec.Vec Std.Usize) (f : seed_engine.fq.F)
  (k1 : seed_engine.k.K) :
  Result ((alloc.vec.Vec Std.U8) × seed_engine.fq.F × seed_engine.k.K)
  := do
  loop
    (fun (iter1, attempt1, out1, f1, k2) => sign.Step.nonce_loop.body share i a
      i1 p a1 a2 v a3 m a4 me v1 v2 v3 v4 v5 v6 v7 a5 o a6 layer limits c_hat
      i2 k signers iter1 attempt1 out1 f1 k2)
    (iter, attempt, out, f, k1)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::nonce]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.nonce
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (view1 : view.View) (attempt : items.Attempt) (nonce : items.Item)
  (out : alloc.vec.Vec Std.U8) :
  Result ((seed_engine.fq.F × seed_engine.k.K) × (alloc.vec.Vec Std.U8))
  := do
  let c_hat ← sign.transform view1.c
  let e ← profile.Profile.small share.group.profile
  let i ← seed_engine.fq.lagrange self.signers share.me
  let i1 ← seed_engine.small.Small.lagrange e self.signers share.me
  let k ← seed_engine.k.K.embed e i1
  let s := alloc.vec.Vec.deref nonce.points
  let s1 := alloc.vec.Vec.deref share.s1
  let v ← sign.shifted s c_hat s1 8#u32 i
  let out1 ← sign.Step.send_residues self share layer limits v out
  let signers ← seed_engine.program.members self.signers
  let i2 := alloc.vec.Vec.len signers
  let (out2, f, k1) ←
    sign.Step.nonce_loop share { start := 0#usize, «end» := i2 } self.signers
      self.d self.number share.group.profile share.group.holders
      share.group.kid share.group.pk share.group.tr share.group.a share.group.t
      share.me share.s1 share.s2 share.tag share.bit_tag share.tags
      share.bit_tags share.sigmas share.own share.origin share.setup layer
      limits attempt out1 c_hat i k signers seed_engine.fq.F.ZERO
      seed_engine.k.K.ZERO
  ok ((f, k1), out2)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::block]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.block
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (view1 : view.View) (block : items.Item) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len block.points
  let n ← i / 256#usize
  let i1 ← self.number - 1#usize
  let i2 ← i1 * n
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Array
      Std.U32 256#usize)) share.s2 { start := i2 }
  let key1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U32 256#usize)) s { «end» := n }
  let weight ← seed_engine.fq.lagrange self.signers share.me
  let s1 := alloc.vec.Vec.deref block.points
  let a ← sign.transform view1.c
  let i3 ← mldsa.ring.Q - 16#u32
  let values1 ← sign.shifted s1 a key1 i3 weight
  sign.Step.send_residues self share layer limits values1 out

/-- [nunatak_cores::sign::element]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.element
  (words : Slice Std.U64) (i : Std.Usize) : Result seed_engine.k.K := do
  let i1 ← 4#usize * i
  let i2 ← Slice.index_usize words i1
  let i3 ← 4#usize * i
  let i4 ← i3 + 1#usize
  let i5 ← Slice.index_usize words i4
  let i6 ← 4#usize * i
  let i7 ← i6 + 2#usize
  let i8 ← Slice.index_usize words i7
  let i9 ← 4#usize * i
  let i10 ← i9 + 3#usize
  let i11 ← Slice.index_usize words i10
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [nunatak_cores::sign::pack_slot]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.pack_slot_loop0.body
  (top : Slice Std.U64) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (block : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some b =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut part)
    let i ← b * count
    let i1 ← b * block
    let s1 ← values.gather_bits s i top i1 1#usize runs
    let part1 := deref_mut_back s1
    ok (cont (iter1, part1))

/-- [nunatak_cores::sign::pack_slot]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.pack_slot_loop0
  (iter : core.ops.range.Range Std.Usize) (top : Slice Std.U64)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (block : Std.Usize)
  (count : Std.Usize) (part : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, part1) => sign.pack_slot_loop0.body top runs block count iter1
      part1)
    (iter, part)

/-- [nunatak_cores::sign::pack_slot]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.pack_slot_loop1.body
  (part : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref part
    let k ← sign.element s i
    let out1 ← alloc.vec.Vec.push out k
    ok (cont (iter1, out1))

/-- [nunatak_cores::sign::pack_slot]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.pack_slot_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec seed_engine.k.K)
  (part : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => sign.pack_slot_loop1.body part iter1 out1)
    (iter, out)

/-- [nunatak_cores::sign::pack_slot]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.pack_slot
  (top : Slice Std.U64) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (blocks : Std.Usize) (block : Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let count ← values.count runs
  let i ← blocks * count
  let i1 ← core.num.Usize.div_ceil i 256#usize
  let i2 ← 4#usize * i1
  let part ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let part1 ←
    sign.pack_slot_loop0 { start := 0#usize, «end» := blocks } top runs block
      count part
  let i3 := alloc.vec.Vec.len part1
  let i4 ← i3 / 4#usize
  sign.pack_slot_loop1 { start := 0#usize, «end» := i4 } out part1

/-- [nunatak_cores::sign::packed]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.packed_loop0.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (top : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        top i6
    let i8 ← lift (i7 ||| i5)
    let top1 := index_mut_back i8
    ok (cont (iter1, top1))

/-- [nunatak_cores::sign::packed]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.packed_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (top : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, top1) => sign.packed_loop0.body v iter1 top1)
    (iter, top)

/-- [nunatak_cores::sign::packed]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.packed_loop1.body
  (limits : view.Limits) (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (top : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec seed_engine.k.K)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 := alloc.vec.Vec.deref top
    let (v, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.U64)))
        limits.slots s
    let i9 ← 4#usize * i2
    let i10 ←
      profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let out1 ← sign.pack_slot s1 v i9 i10 out
    ok (cont (iter1, out1))

/-- [nunatak_cores::sign::packed]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.packed_loop1
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (top : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => sign.packed_loop1.body limits f i i1 i2 i3 i4 i5 i6 a
      i7 i8 b top iter1 out1)
    (iter, out)

/-- [nunatak_cores::sign::packed]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.packed
  (share : key.Share) (limits : view.Limits) (view1 : view.View) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let i ← 4#usize * profile.CORE
  let i1 ← i / 64#usize
  let top ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := alloc.vec.Vec.len view1.top
  let top1 ← sign.packed_loop0 { start := 0#usize, «end» := i2 } view1.top top
  let i3 := alloc.vec.Vec.len share.bit_tag
  let out := alloc.vec.Vec.with_capacity seed_engine.k.K i3
  sign.packed_loop1 { start := 0#usize, «end» := share.group.profile.slots }
    limits share.group.profile.form share.group.profile.n share.group.profile.f
    share.group.profile.stages share.group.profile.nonce_digits
    share.group.profile.block_digits share.group.profile.middle
    share.group.profile.cell_bits share.group.profile.masks
    share.group.profile.slots share.group.profile.approvers
    share.group.profile.sealed top1 out

/-- [nunatak_cores::sign::opened]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.opened_loop.body
  (psi : Array (Array Std.U32 256#usize) 5#usize)
  (low : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ← lift (Array.to_slice psi)
    let s2 ← lift (Array.to_slice low)
    let f ← key.slot s1 s2 s
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [nunatak_cores::sign::opened]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.opened_loop
  (iter : core.ops.range.Range Std.Usize)
  (psi : Array (Array Std.U32 256#usize) 5#usize)
  (low : Array (Array Std.U32 256#usize) 6#usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => sign.opened_loop.body psi low iter1 out1)
    (iter, out)

/-- [nunatak_cores::sign::opened]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.opened
  (view1 : view.View) : Result (alloc.vec.Vec seed_engine.fq.F) := do
  let out := alloc.vec.Vec.with_capacity seed_engine.fq.F key.SLOTS
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut view1.psi)
  let s1 ← mldsa.ring.vector_ntt s 5#usize
  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut view1.low)
  let s3 ← mldsa.ring.vector_ntt s2 6#usize
  let low := to_slice_mut_back1 s3
  let psi := to_slice_mut_back s1
  sign.opened_loop { start := 0#usize, «end» := key.SLOTS } psi low out

/-- [nunatak_cores::sign::check]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.check_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F)
  (differs : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.fq.F ×
    Std.U64) (seed_engine.fq.F × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, differs))
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let differs1 ← lift (differs ||| i2)
    ok (cont (iter1, x, differs1))

/-- [nunatak_cores::sign::check]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.check_loop
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F)
  (differs : Std.U64) :
  Result (seed_engine.fq.F × Std.U64)
  := do
  loop
    (fun (iter1, x1, differs1) => sign.check_loop.body iter1 x1 differs1)
    (iter, x, differs)

/-- [nunatak_cores::sign::check]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.check
  (share : key.Share) (limits : view.Limits) (view1 : view.View)
  (own : (seed_engine.fq.F × seed_engine.k.K))
  (sums : (seed_engine.fq.F × seed_engine.k.K)) :
  Result Bool
  := do
  let sent ← sign.opened view1
  let bits ← sign.packed share limits view1
  let (f, k) := own
  let (f1, k1) := sums
  let f2 ← seed_engine.fq.F.plus f f1
  let s := alloc.vec.Vec.deref share.tag
  let s1 := alloc.vec.Vec.deref sent
  let f3 ← seed_engine.fq.F.dot s s1
  let x ← seed_engine.fq.F.minus f2 f3
  let k2 ← seed_engine.k.K.plus k k1
  let s2 := alloc.vec.Vec.deref share.bit_tag
  let s3 := alloc.vec.Vec.deref bits
  let k3 ← seed_engine.k.K.dot s2 s3
  let y ← seed_engine.k.K.plus k2 k3
  let i ← Array.index_usize y 0#usize
  let i1 ← Array.index_usize y 1#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize y 2#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← Array.index_usize y 3#usize
  let differs ← lift (i4 ||| i5)
  let (x1, differs1) ←
    sign.check_loop { start := 0#usize, «end» := seed_engine.fq.DEGREE } x
      differs
  let _ ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes x1
  let _ ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes y
  ct.open core.core.marker.CopyBool (differs1 = 0#u64)

/-- [nunatak_cores::sign::next]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.next
  (limits : view.Limits) (d : Array Std.U8 64#usize) (reply : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← rule.PAD_VIEW
  let b ← view.Limits.holds limits i
  if b
  then
    let s ← lift (Array.to_slice d)
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, reply ]))
    seed_engine.hash.digest (Rust.toStr "nunatak-cores/reply") s1
  else ok d

/-- [nunatak_cores::sign::add_planes]: loop body 2:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.add_planes_loop0_loop0_loop0.body
  (attempt : items.Attempt) (mask : Slice Std.U64) (w : Std.Usize)
  (c : Std.Usize) (digit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    ((Slice Std.U64) × items.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, attempt))
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) attempt.w digit
    let i1 ← c * w
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i2
    let i4 ← Slice.index_usize mask i
    let i5 ← lift (i3 &&& i4)
    let i6 ← digit * w
    let i7 ← i6 + i
    let i8 ← Slice.index_usize words i7
    let i9 ← lift (i8 ^^^ i5)
    let s ← Slice.update words i7 i9
    ok (cont (iter1, s))

/-- [nunatak_cores::sign::add_planes]: loop 2:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.add_planes_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : items.Attempt) (mask : Slice Std.U64) (w : Std.Usize)
  (c : Std.Usize) (digit : Std.Usize) :
  Result ((Slice Std.U64) × items.Attempt)
  := do
  loop
    (fun (iter1, words1) => sign.add_planes_loop0_loop0_loop0.body attempt mask
      w c digit iter1 words1)
    (iter, words)

/-- [nunatak_cores::sign::add_planes]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.add_planes_loop0_loop0.body
  (mask : Slice Std.U64) (w : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : items.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    items.Attempt) ((Slice Std.U64) × items.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (words, attempt))
  | some digit =>
    let (words1, attempt1) ←
      sign.add_planes_loop0_loop0_loop0 { start := 0#usize, «end» := w } words
        attempt mask w c digit
    ok (cont (iter1, words1, attempt1))

/-- [nunatak_cores::sign::add_planes]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.add_planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : items.Attempt) (mask : Slice Std.U64) (w : Std.Usize)
  (c : Std.Usize) :
  Result ((Slice Std.U64) × items.Attempt)
  := do
  loop
    (fun (iter1, words1, attempt1) => sign.add_planes_loop0_loop0.body mask w c
      iter1 words1 attempt1)
    (iter, words, attempt)

/-- [nunatak_cores::sign::add_planes]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.add_planes_loop0.body
  (mask : Slice Std.U64) (i : Std.Usize) (i1 : Std.U8) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : items.Attempt) (column : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    items.Attempt × Std.U8) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some c =>
    let i2 ← lift (column &&& 1#u8)
    let i3 ← if i2 = 1#u8
             then ok 4#usize
             else ok 0#usize
    let (words1, attempt1) ←
      sign.add_planes_loop0_loop0 { start := 0#usize, «end» := i3 } words
        attempt mask w c
    let column1 ← seed_engine.small.Small.double { m := i, low := i1 } column
    ok (cont (iter1, words1, attempt1, column1))

/-- [nunatak_cores::sign::add_planes]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.add_planes_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (attempt : items.Attempt) (mask : Slice Std.U64) (i : Std.Usize)
  (i1 : Std.U8) (column : Std.U8) (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1, attempt1, column1) => sign.add_planes_loop0.body mask
      i i1 w iter1 words1 attempt1 column1)
    (iter, words, attempt, column)

/-- [nunatak_cores::sign::add_planes]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.add_planes
  (words : Slice Std.U64) (attempt : items.Attempt) (mask : Slice Std.U64)
  (e : seed_engine.small.Small) (column : Std.U8) :
  Result (Slice Std.U64)
  := do
  let w ← profile.CORE / 64#usize
  sign.add_planes_loop0 { start := 0#usize, «end» := e.m } words attempt mask
    e.m e.low column w

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::top]: loop body 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.top_loop0.body
  (self : sign.Step) (i : Std.Usize) (limits : view.Limits)
  (attempt : items.Attempt) (f : profile.Form) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (b : Bool) (e : seed_engine.small.Small)
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (sign.Step × view.Limits × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, limits, words))
  | some s =>
    let i10 ←
      profile.Profile.slot
        {
          form := f,
          n := i1,
          f := i2,
          stages := i3,
          nonce_digits := i4,
          block_digits := i5,
          middle := i6,
          cell_bits := i7,
          masks := a,
          slots := i8,
          approvers := i9,
          sealed := b
        } s
    let column ← seed_engine.small.Small.lagrange_at e self.signers i i10
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut words)
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.U64)))
        limits.slots s
    let s2 := alloc.vec.Vec.deref v
    let s3 ← sign.add_planes s1 attempt s2 e column
    let words1 := deref_mut_back s3
    ok (cont (iter1, words1))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::top]: loop 0:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.top_loop0
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step) (i : Std.Usize)
  (limits : view.Limits) (attempt : items.Attempt) (f : profile.Form)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i8 : Std.Usize) (i9 : Std.Usize) (b : Bool)
  (e : seed_engine.small.Small) (words : alloc.vec.Vec Std.U64) :
  Result (sign.Step × view.Limits × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, words1) => sign.Step.top_loop0.body self i limits attempt f i1
      i2 i3 i4 i5 i6 i7 a i8 i9 b e iter1 words1)
    (iter, words)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::top]: loop body 2:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.top_loop1_loop0.body
  (pad : Array Std.U8 768#usize) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some b =>
    let i ← Array.index_usize pad b
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← b % 8#usize
    let i3 ← 8#usize * i2
    let i4 ← i1 <<< i3
    let i5 ← b / 8#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        words i5
    let i7 ← lift (i6 ^^^ i4)
    let words1 := index_mut_back i7
    ok (cont (iter1, words1))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::top]: loop 2:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.top_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64)
  (pad : Array Std.U8 768#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => sign.Step.top_loop1_loop0.body pad iter1 words1)
    (iter, words)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::top]: loop body 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.sign.Step.top_loop1.body
  (self : sign.Step) (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (i9 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a5 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a6 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec Std.U64) (pad : Array Std.U8 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (Array Std.U8 768#usize)) ((alloc.vec.Vec Std.U64) × (Array
    Std.U8 768#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (words, pad))
  | some i10 =>
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i10
    let s ←
      sign.Step.stream self
        {
          group :=
            {
              profile :=
                {
                  form := f,
                  n := i,
                  f := i1,
                  stages := i2,
                  nonce_digits := i3,
                  block_digits := i4,
                  middle := i5,
                  cell_bits := i6,
                  masks := a,
                  slots := i7,
                  approvers := i8,
                  sealed := b
                },
              holders := a1,
              kid := a2,
              pk := v,
              tr := a3,
              a := m,
              t := a4
            },
          me := i9,
          s1 := v1,
          s2 := v2,
          tag := v3,
          bit_tag := v4,
          tags := v5,
          bit_tags := v6,
          sigmas := v7,
          own := a5,
          origin := o,
          setup := a6
        } layer limits i11
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut pad)
    let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
    let i12 ← view.TOP_BYTES
    let pad1 := to_slice_mut_back s2
    let words1 ←
      sign.Step.top_loop1_loop0 { start := 0#usize, «end» := i12 } words pad1
    ok (cont (iter1, words1, pad1))

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::top]: loop 1:
    Source: 'nunatak-cores/src/sign.rs' -/
@[rust_loop]
def _root_.nunatak_cores.sign.Step.top_loop1
  (iter : core.ops.range.Range Std.Usize) (self : sign.Step) (f : profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (i9 : Std.Usize) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a5 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a6 : Array Std.U8 64#usize)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (words : alloc.vec.Vec Std.U64) (others : alloc.vec.Vec Std.Usize)
  (pad : Array Std.U8 768#usize) :
  Result ((alloc.vec.Vec Std.U64) × (Array Std.U8 768#usize))
  := do
  loop
    (fun (iter1, words1, pad1) => sign.Step.top_loop1.body self f i i1 i2 i3 i4
      i5 i6 a i7 i8 b a1 a2 v a3 m a4 i9 v1 v2 v3 v4 v5 v6 v7 a5 o a6 layer
      limits others iter1 words1 pad1)
    (iter, words, pad)

/-- [nunatak_cores::sign::{nunatak_cores::sign::Step}::top]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.Step.top
  (self : sign.Step) (share : key.Share)
  (layer : Slice (Array Std.U8 32#usize)) (limits : view.Limits)
  (attempt : items.Attempt) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let e ← profile.Profile.small share.group.profile
  let i ← 4#usize * profile.CORE
  let i1 ← i / 64#usize
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let (self1, limits1, words1) ←
    sign.Step.top_loop0
      { start := 0#usize, «end» := share.group.profile.slots } self share.me
      limits attempt share.group.profile.form share.group.profile.n
      share.group.profile.f share.group.profile.stages
      share.group.profile.nonce_digits share.group.profile.block_digits
      share.group.profile.middle share.group.profile.cell_bits
      share.group.profile.masks share.group.profile.slots
      share.group.profile.approvers share.group.profile.sealed e words
  let others ← sign.Step.others self1 share.me limits1
  let pad := Array.repeat 768#usize 0#u8
  let i2 := alloc.vec.Vec.len others
  let (words2, pad1) ←
    sign.Step.top_loop1 { start := 0#usize, «end» := i2 } self1
      share.group.profile.form share.group.profile.n share.group.profile.f
      share.group.profile.stages share.group.profile.nonce_digits
      share.group.profile.block_digits share.group.profile.middle
      share.group.profile.cell_bits share.group.profile.masks
      share.group.profile.slots share.group.profile.approvers
      share.group.profile.sealed share.group.holders share.group.kid
      share.group.pk share.group.tr share.group.a share.group.t share.me
      share.s1 share.s2 share.tag share.bit_tag share.tags share.bit_tags
      share.sigmas share.own share.origin share.setup layer limits1 words1
      others pad
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) pad1
  let s := alloc.vec.Vec.deref words2
  ct.open_slice core.marker.CopyU64 s
  let s1 := alloc.vec.Vec.deref words2
  let i3 ← 4#usize * profile.CORE
  seed_engine.wire.put_bits out s1 i3

/-- [nunatak_cores::sign::first]:
    Source: 'nunatak-cores/src/sign.rs' -/
def _root_.nunatak_cores.sign.first
  (limits : view.Limits) (batch1 : Array Std.U8 64#usize) (k : Std.Usize)
  (message : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← rule.PAD_ATTEMPT
  let b ← view.Limits.holds limits i
  let k1 ← if b
           then ok (UScalar.cast .U8 k)
           else ok 0#u8
  let i1 ← rule.PAD_MESSAGE
  let b1 ← view.Limits.holds limits i1
  let message1 ← if b1
                 then ok message
                 else ok (Array.repeat 64#usize 0#u8)
  let s ← lift (Array.to_slice batch1)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ k1 ]))
  let s2 ← lift (Array.to_slice message1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.digest (Rust.toStr "nunatak-cores/view") s3

end nunatak_cores
